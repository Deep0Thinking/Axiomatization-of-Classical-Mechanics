/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
import VersoManual
import VersoBlueprint.PreviewManifest
import AOCMVerso.Blueprint

open Verso Doc Verso.Genre.Manual

open Verso.Output.Html in
def aocmConfig : RenderConfig := {
  htmlDepth := 2
  extraFiles := [("assets/aocm.css", "aocm.css")]
  extraHead := #[{{<link rel="stylesheet" href="/aocm.css"/>}}]
  extraContents := #[{{<nav class="aocm-project-nav" aria-label="Project navigation">
    <a href="/../">"AOCM"</a>
    <a href="/../paper.html">"Paper"</a>
    <a href="/../coverage.html">"Coverage"</a>
    <a href="/">"Blueprint"</a>
    <a href="/../documentation/">"Documentation"</a>
  </nav>}}]
}

-- Compile the complete manuscript declaration catalogue within a bounded budget.
set_option maxHeartbeats 2000000 in
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc AOCMVerso.Blueprint) args
    (extensionImpls := by exact extension_impls%)
    (config := aocmConfig)
