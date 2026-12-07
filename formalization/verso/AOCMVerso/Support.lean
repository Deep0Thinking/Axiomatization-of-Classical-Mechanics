/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.ExternalRefSnapshot

open Lean Verso Doc Elab Verso.Genre.Manual Verso.ArgParse
open Verso.Output.Html

namespace AOCMVerso

/-! Presentation extensions preserve the manuscript's block types and numbering
while using native Blueprint wrapper, heading, content, and proof styles.
The native Verso Blueprint nodes describe individual compiled Lean declarations.
-/

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

structure PaperBlock where
  kind : String
  number : String
  title : String
  anchor : String
deriving ToJson, FromJson, Quote

block_extension paperBlock (data : PaperBlock) where
  data := toJson data
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some fun _ goB _ data contents => do
    let .ok b := fromJson? (α := PaperBlock) data
      | pure .empty
    let body ← contents.mapM goB
    let attrs := if b.anchor.isEmpty then #[] else #[("id", b.anchor)]
    let kind := b.kind.toLower
    pure {{<section class={{s!"aocm-block bp_wrapper bp_kind_{kind}_wrapper"}} {{attrs}}>
      {{if b.kind.isEmpty then .empty else
        {{<h3 class={{s!"aocm-block-heading bp_heading bp_kind_{kind}_heading"}}><span>
          {{.text true (b.kind ++ (if b.number.isEmpty then "" else " " ++ b.number))}}
          {{if b.title.isEmpty then .empty else
            {{<span class="aocm-block-title">" "<b>"("</b>{{.text true b.title}}<b>")"</b></span>}}}}
        </span></h3>}}}}
      <div class={{s!"bp_content bp_kind_{kind}_content"}}>{{body}}</div>
    </section>}}

instance [Monad m] [MonadError m] : FromArgs PaperBlock m where
  fromArgs := PaperBlock.mk <$> .positional `kind .string
    <*> .positional `number .string <*> .positional `title .string
    <*> .positional `anchor .string

@[directive] def aocm_block : DirectiveExpanderOf PaperBlock
  | cfg, contents => do
    let contents ← contents.mapM elabBlock
    ``(Verso.Doc.Block.other (paperBlock $(quote cfg)) #[$contents,*])

block_extension paperProof where
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some fun _ goB _ _ contents => do
    let body ← contents.mapM goB
    pure {{<details class="aocm-proof bp_wrapper bp_kind_proof_wrapper">
      <summary class="bp_heading bp_kind_proof_heading">"Proof"</summary>
      <div class="bp_content bp_kind_proof_content">{{body}}</div>
    </details>}}

@[directive] def aocm_proof : DirectiveExpanderOf Unit
  | (), contents => do
    let contents ← contents.mapM elabBlock
    ``(Verso.Doc.Block.other (paperProof) #[$contents,*])

block_extension paperLinks where
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some fun _ goB _ _ contents => do
    let body ← contents.mapM goB
    pure {{<div class="aocm-links">{{body}}</div>}}

@[directive] def aocm_links : DirectiveExpanderOf Unit
  | (), contents => do
    let contents ← contents.mapM elabBlock
    ``(Verso.Doc.Block.other (paperLinks) #[$contents,*])

end AOCMVerso
