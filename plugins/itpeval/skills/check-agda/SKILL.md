---
name: check-agda
description: Check an Agda port in safe mode with its library imports, implicit arguments and termination obligations.
---

# Check an Agda proof

Check the target module with `agda --safe File.agda` using the project's library and include settings. Safe mode also constrains imports. Resolve holes and unsolved metas. Examine postulates, coverage and positivity overrides, and termination pragmas. Preserve universe levels and implicit or instance arguments when mapping the source statement to an Agda type.

Bind a witness of the expected type to the exported target name and check that module under the same settings. For a development that requires features incompatible with safe mode, record that requirement as a change in the trust assumptions. [Safe Agda](https://agda.readthedocs.io/en/stable/language/safe-agda.html)

ITPEval's default Agda port checker uses safe mode. The locked proof profile adds the named witness. Safe mode does not produce a per-theorem list of transitive axioms.
