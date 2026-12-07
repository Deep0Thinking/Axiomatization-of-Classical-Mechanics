/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
import DocGen4

/-! Generate AOCM documentation using doc-gen4's default page and asset renderers.
Only project selection and source URLs are supplied here; no theme is overridden.
-/


open Lean DocGen4 DocGen4.Output

def main (args : List String) : IO Unit := do
  let [destination, sourceRoot] := args
    | throw <| IO.userError "Usage: Export.lean BUILD_DIRECTORY SOURCE_ROOT"
  let result ← load (.analyzePrefixModules `AOCM)
  let modules := result.moduleInfo.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let context : SiteContext := {
    result
    sourceLinker := fun name =>
      let file := "/".intercalate (name.components.map (·.toString)) ++ ".lean"
      SourceLinker.mkGithubSourceLinker (sourceRoot ++ "/formalization/" ++ file)
    refsMap := {}
  }
  let base : SiteBaseContext := {
    buildDir := destination
    hierarchy := Hierarchy.fromArray (modules.map (·.1))
    depthToRoot := 0
    currentName := none
    refs := #[]
  }
  IO.FS.createDirAll (basePath base.buildDir)
  IO.FS.createDirAll (declarationsBasePath base.buildDir)
  let mut exported : Array JsonModule := #[]
  for (name, mod) in modules do
    let config := { base with
      currentName := some name
      depthToRoot := name.components.dropLast.length }
    let (metadata, _) := (moduleToJsonModule mod).run {} context base
    let (page, state) := (moduleToHtml mod).run {} context config
    unless state.errors.isEmpty do
      throw <| IO.userError s!"{name}: {state.errors}"
    let path := basePath base.buildDir / moduleNameToFile name
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path page.toString
    IO.FS.writeFile (declarationsBasePath base.buildDir / s!"backrefs-{name}.json")
      (toJson state.backrefs).compress
    IO.FS.writeFile (declarationsBasePath base.buildDir / s!"declaration-data-{name}.bmp")
      (toJson metadata).compress
    exported := exported.push metadata
  htmlOutputIndex base exported #[]
  headerDataOutput base.buildDir
  IO.FS.writeFile (base.buildDir / "aocm-modules.json") (toJson exported).compress
  IO.println s!"Generated default doc-gen4 pages for {exported.size} AOCM modules."
