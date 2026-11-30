import AOCMVerso.Chapters.Chapter1
import AOCMVerso.Chapters.Chapter2
import AOCMVerso.Chapters.Chapter3
import AOCMVerso.Chapters.Chapter4
import AOCMVerso.Chapters.Chapter5
import AOCMVerso.Chapters.Chapter6
import AOCMVerso.Chapters.Chapter7
import AOCMVerso.Chapters.Chapter8
import AOCMVerso.Chapters.Chapter9
import AOCMVerso.Chapters.Chapter10
import AOCMVerso.Chapters.Chapter11
import AOCMVerso.Chapters.Chapter12
import AOCMVerso.Chapters.ChapterA
import AOCMVerso.Declarations.Formal1
import AOCMVerso.Declarations.Formal2
import AOCMVerso.Declarations.Formal3
import AOCMVerso.Declarations.Formal4
import AOCMVerso.Declarations.Formal5
import AOCMVerso.Declarations.Formal6
import AOCMVerso.Declarations.Formal7
import AOCMVerso.Declarations.Formal8
import AOCMVerso.Declarations.Formal9
import AOCMVerso.Declarations.Formal10
import AOCMVerso.Declarations.Formal11
import AOCMVerso.Declarations.Formal12
import AOCMVerso.Declarations.FormalA
import AOCMVerso.References
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary

open Verso.Genre Verso.Genre.Manual Informal

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#doc (Manual) "AOCM Blueprint" =>
%%%
tag := "aocm-blueprint"
%%%

The manuscript's mathematical development, linked to its Lean formalization.

[Dependency graph](/Dependency-Graph/) · [Progress](/Blueprint-Summary/) · [Coverage](/../coverage.html)

{include 0 AOCMVerso.Chapters.Chapter1}
{include 0 AOCMVerso.Chapters.Chapter2}
{include 0 AOCMVerso.Chapters.Chapter3}
{include 0 AOCMVerso.Chapters.Chapter4}
{include 0 AOCMVerso.Chapters.Chapter5}
{include 0 AOCMVerso.Chapters.Chapter6}
{include 0 AOCMVerso.Chapters.Chapter7}
{include 0 AOCMVerso.Chapters.Chapter8}
{include 0 AOCMVerso.Chapters.Chapter9}
{include 0 AOCMVerso.Chapters.Chapter10}
{include 0 AOCMVerso.Chapters.Chapter11}
{include 0 AOCMVerso.Chapters.Chapter12}
{include 0 AOCMVerso.Chapters.ChapterA}

# Lean declarations
%%%
tag := "formal-declarations"
number := false
%%%

Each graph node represents one Lean declaration. A paper block may link to
several declarations. The graph records direct references between these mapped
declarations; unlisted helper declarations are not expanded. The manuscript's
mathematical statements and the Lean types must still be compared by review.

{include 2 AOCMVerso.Declarations.Formal1}
{include 2 AOCMVerso.Declarations.Formal2}
{include 2 AOCMVerso.Declarations.Formal3}
{include 2 AOCMVerso.Declarations.Formal4}
{include 2 AOCMVerso.Declarations.Formal5}
{include 2 AOCMVerso.Declarations.Formal6}
{include 2 AOCMVerso.Declarations.Formal7}
{include 2 AOCMVerso.Declarations.Formal8}
{include 2 AOCMVerso.Declarations.Formal9}
{include 2 AOCMVerso.Declarations.Formal10}
{include 2 AOCMVerso.Declarations.Formal11}
{include 2 AOCMVerso.Declarations.Formal12}
{include 2 AOCMVerso.Declarations.FormalA}

{blueprint_graph}
{blueprint_summary}

{include 0 AOCMVerso.References}
