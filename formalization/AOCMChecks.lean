/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

import all AOCM
import Lean.ImportingFlag
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Trust audit

Inspect every AOCM declaration, reject statement/definition holes, and record
direct and transitive proof admissions for the external validation script.
-/

open Lean Elab Command in
run_cmd do
  -- `import all` on an umbrella does not expose its transitive imports' private
  -- bodies. Load the same complete environment used by the native exporter.
  -- This single-threaded inspection loads the same pinned native modules that
  -- are already in use. Retain their regions while the extension state is live.
  liftIO (unsafe enableInitializersExecution)
  let env ← liftIO <| importModules #[{ module := `AOCM }] {}
    (leakEnv := true) (loadExts := true) (level := .private)
  let mut count : Nat := 0
  let mut used : Array Name := #[]
  let mut names : Array String := #[]
  let mut direct : Array String := #[]
  let mut dependent : Array String := #[]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]
  for (name, info) in env.constants.toList do
    let owned := match env.getModuleIdxFor? name with
      | some index =>
        let source := env.header.moduleNames[index.toNat]!
        source == `AOCM || source.toString.startsWith "AOCM."
      | none => false
    if owned then
      count := count + 1
      names := names.push name.toString
      if info.type.hasSorry then
        throwError "Admission in the statement of {name} is forbidden"
      if let some value := info.value? (allowOpaque := true) then
        if value.hasSyntheticSorry then
          throwError "Elaboration-error admission in {name} is forbidden"
        if value.hasSorry then
          match info with
          | .thmInfo _ => direct := direct.push name.toString
          | _ => throwError "Direct admissions must be named theorem obligations: {name}"
      let axioms ← withEnv env <| collectAxioms name
      if axioms.contains ``sorryAx then dependent := dependent.push name.toString
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unexpected axiom in {name}: {ax}"
        unless used.contains ax do used := used.push ax
  if count == 0 then throwError "The AOCM library was not imported."
  let report := Json.mkObj [
    ("declarationsChecked", toJson count),
    ("declarations", toJson (names.qsort (· < ·))),
    ("directAdmissions", toJson (direct.qsort (· < ·))),
    ("admissionDependent", toJson (dependent.qsort (· < ·))),
    ("axioms", toJson ((used.map Name.toString).qsort (· < ·)))]
  -- CI checks use a temporary destination without rewriting the recorded audit.
  let directory ← liftIO <| IO.getEnv "AOCM_AUDIT_DIRECTORY"
  let target := System.FilePath.mk (directory.getD "validation")
  liftIO <| IO.FS.createDirAll target
  liftIO <| IO.FS.writeFile (target / "axioms.json") report.pretty
  logInfo m!"AOCM trust audit: {count} declarations; {direct.size} direct admissions; {dependent.size} admission-dependent declarations; dependencies: {used}."
