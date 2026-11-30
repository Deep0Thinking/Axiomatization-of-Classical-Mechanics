#!/usr/bin/env python3
"""Validate source-backed Lean imports and the project's mathematical boundaries."""
from collections import Counter
from pathlib import Path
import json
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "formalization"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source_imports(source, *, public_only=False):
    """Read one-module-per-line imports, including Lean's visibility modifiers."""
    pattern = r"^(?P<public>public\s+)?(?:meta\s+)?import(?:\s+all)?\s+(\S+)\s*$"
    return [match.group(2) for match in re.finditer(pattern, source, re.M)
            if not public_only or match.group("public")]


def validate_graph(graph, policy, exports):
    """Reject cycles, missing sources, omitted exports and forbidden dependencies."""
    require(set(exports) == set(graph),
            f"Public import inventory differs from library sources: {set(exports) ^ set(graph)}")
    require(len(exports) == len(set(exports)), "Duplicate public import")
    closures = {}
    active = []

    def visit(module):
        require(module in graph, f"Import has no source file: {module}")
        require(module not in active, f"Import cycle: {' -> '.join(active + [module])}")
        if module in closures:
            return closures[module]
        group = module.split(".")[1]
        require(group in policy["groups"], f"Unregistered subject directory: {group}")
        active.append(module)
        closure = set()
        for dependency in graph[module]:
            require(dependency in graph, f"Import has no source file: {module} -> {dependency}")
            target_group = dependency.split(".")[1]
            require(target_group in policy["groups"][group],
                    f"Forbidden subject dependency: {module} -> {dependency}")
            closure.add(dependency)
            closure.update(visit(dependency))
        active.pop()
        closures[module] = closure
        return closure

    for module in graph:
        visit(module)
    for module, forbidden in policy["isolatedModules"].items():
        require(module in closures, f"Missing isolated entry point: {module}")
        violations = sorted(m for m in closures[module] if m.split(".")[1] in forbidden)
        require(not violations, f"Isolation regression in {module}: {violations}")
    return closures


def validate_test_entry_points(modules, exports, targets, audit_imports):
    """Keep interface checks in the default build and out of the trust-audit module."""
    require(set(exports) == set(modules) and len(exports) == len(set(exports)),
            "Test import inventory differs from test sources")
    require({"AOCM", "AOCMTest", "AOCMChecks"} <= set(targets),
            "Default targets must include the library, interface tests and trust audit")
    require("AOCM" in audit_imports, "Trust audit must import the library umbrella")
    require(not any(m.startswith("AOCMTest") for m in audit_imports),
            "Trust audit must not depend on interface tests")


def check_architecture():
    policy = json.loads((LEAN / "architecture.json").read_text())
    graph = {}
    for path in sorted((LEAN / "AOCM").rglob("*.lean")):
        parts = path.relative_to(LEAN).with_suffix("").parts
        require(len(parts) >= 3, f"Library module must belong to a subject directory: {path}")
        require(all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", p) for p in parts),
                f"Module path must use UpperCamelCase components: {path}")
        module = ".".join(parts)
        source = path.read_text()
        imports = source_imports(source)
        require(imports == sorted(set(imports)), f"Unsorted or repeated imports: {module}")
        require("AOCM" not in imports, f"Library imports its own umbrella: {module}")
        require(not any(m.startswith(("AOCMTest", "AOCMChecks", "AOCMBlueprint", "Architect", "AOCMVerso", "Verso"))
                        for m in imports),
                f"Library imports validation or documentation code: {module}")
        require("Mathlib" not in imports, f"Import the needed mathlib modules: {module}")
        require(re.search(r"/-!\n# [^\n]+\n", source), f"Missing module documentation: {module}")
        graph[module] = [m for m in imports if m.startswith("AOCM.")]
    exports = source_imports((LEAN / "AOCM.lean").read_text(), public_only=True)
    closures = validate_graph(graph, policy, exports)
    tests = sorted(".".join(p.relative_to(LEAN).with_suffix("").parts)
                   for p in (LEAN / "AOCMTest").rglob("*.lean"))
    test_exports = source_imports((LEAN / "AOCMTest.lean").read_text(), public_only=True)
    audit_imports = source_imports((LEAN / "AOCMChecks.lean").read_text())
    targets = tomllib.loads((LEAN / "lakefile.toml").read_text())["defaultTargets"]
    validate_test_entry_points(tests, test_exports, targets, audit_imports)
    require(set(targets) == {"AOCM", "AOCMTest", "AOCMChecks"},
            "Documentation belongs in an isolated package, outside the mathematics build")
    return {
        "modules": len(graph),
        "directProjectImports": sum(map(len, graph.values())),
        "groups": dict(sorted(Counter(m.split(".")[1] for m in graph).items())),
        "imports": graph,
        "isolatedDependencyCounts": {m: len(closures[m]) for m in policy["isolatedModules"]},
        "testModules": tests,
        "defaultTargets": targets,
        "result": "pass",
    }


if __name__ == "__main__":
    result = check_architecture()
    target = LEAN / "validation/architecture.json"
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "imports"}, indent=2))
