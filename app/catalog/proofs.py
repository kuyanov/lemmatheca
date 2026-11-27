"""Run Lean and prepare node verification results without publishing them."""

import json
import subprocess
from pathlib import Path
from tempfile import NamedTemporaryFile

from .node_files import LEAN_MODULE, TOOLCHAIN_MODULES, read_node, read_nodes
from .node_results import PROOF_FIELDS, validate_result


def prepare_proof_results(corpus, formal):
    nodes = read_nodes(corpus)
    results = {}
    bound = [node for node in nodes.values() if node.get("declaration")]
    modules = {node.get("module") for node in bound}
    if any(not isinstance(module, str) or not LEAN_MODULE.fullmatch(module) for module in modules):
        raise ValueError("Every declaration needs a valid Lean module.")
    # Core modules are already supplied by the toolchain, not Lake targets.
    build_modules = sorted(module for module in modules
                           if module.split(".")[0] not in TOOLCHAIN_MODULES)
    # The library target discovers every local module; bindings may also name
    # modules from dependencies that need explicit targets.
    subprocess.run(["lake", "build", "Lemmatheca", *
                   build_modules], cwd=formal, check=True)
    declarations = {node["declaration"] for node in bound}
    source = "\n".join(f"import {module}" for module in sorted(
        modules | {"Lemmatheca.ProofStatus"}))
    source += "\n" + \
        "\n".join(f"#node_status {json.dumps(name, ensure_ascii=False)}" for name in sorted(
            declarations)) + "\n"
    with NamedTemporaryFile(mode="w", suffix=".lean", encoding="utf-8", dir=formal, delete=False) as file:
        path = Path(file.name)
        file.write(source)
    try:
        check = subprocess.run(["lake", "env", "lean", path.name], cwd=formal, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    finally:
        path.unlink(missing_ok=True)
    for line in check.stdout.splitlines():
        if line.startswith("NODE_STATUS "):
            result = json.loads(line.removeprefix("NODE_STATUS "))
            if not isinstance(result, dict) or not isinstance(result.get("declaration"), str):
                raise ValueError(
                    "Invalid Lean proof result: missing declaration name")
            name = result.pop("declaration")
            if name in results or type(result.get("verified")) is not bool:
                raise ValueError(f"Invalid Lean proof result: {name}")
            if result.keys() - {"verified", "signature", "module", "declaration_line"}:
                raise ValueError(
                    f"Unexpected Lean proof result fields: {name}")
            # Generated declarations may have no recorded source range.
            # The optional indexed field must be absent in that case.
            if "declaration_line" in result and result["declaration_line"] is None:
                result.pop("declaration_line")
            results[name] = result
    if results.keys() != declarations:
        raise ValueError(
            "Lean did not report every registered declaration.")
    prepared = {}
    for identifier, node in nodes.items():
        current = read_node(identifier, corpus)
        binding = [current.get("module"), current.get("declaration")]
        saved = {"binding": binding, "verified": False}
        # Editing a binding during compilation cannot borrow its old result.
        if all(binding) and binding == [node.get("module"), node.get("declaration")]:
            result = results[node["declaration"]]
            saved.update({field: result[field] for field in PROOF_FIELDS if field in result})
            defining_module = result.get("module", binding[0])
            if defining_module != binding[0]:
                saved["defining_module"] = defining_module
        validate_result(saved)
        prepared[identifier] = saved
    return prepared
