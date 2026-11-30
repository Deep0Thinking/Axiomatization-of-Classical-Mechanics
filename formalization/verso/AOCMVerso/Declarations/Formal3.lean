import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "3. Initial States and Determinism" =>
%%%
tag := "formal-3"
number := false
%%%

:::group "section-3"
Initial States and Determinism
:::

:::definition "lean:AOCM.EvolutionModel.Motion.HasInitialState" (lean := "AOCM.EvolutionModel.Motion.HasInitialState") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.Motion.HasInitialState`

Paper: [Definition 3.1 (Initial state of a motion)](/chapter-3/#paper-3-1).
:::

:::definition "lean:AOCM.EvolutionModel.Motion.IsMaximal" (lean := "AOCM.EvolutionModel.Motion.IsMaximal") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.Motion.IsMaximal`

Paper: [Definition 3.2 (Maximal motion)](/chapter-3/#paper-3-2).
:::

:::definition "lean:AOCM.EvolutionModel.Motion.Extends" (lean := "AOCM.EvolutionModel.Motion.Extends") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.Motion.Extends`

Paper: [Definition 3.2 (Maximal motion)](/chapter-3/#paper-3-2).
:::

:::theorem "lean:AOCM.EvolutionModel.existsUnique_maximal_motion" (lean := "AOCM.EvolutionModel.existsUnique_maximal_motion") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.existsUnique_maximal_motion`

Paper: [Theorem 3.3 (Local determinism: unique maximal motion)](/chapter-3/#paper-3-3).
:::

:::theorem "lean:AOCM.EvolutionModel.exists_maximal_motion_extending_all" (lean := "AOCM.EvolutionModel.exists_maximal_motion_extending_all") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.exists_maximal_motion_extending_all`

Paper: [Theorem 3.3 (Local determinism: unique maximal motion)](/chapter-3/#paper-3-3).
:::

:::definition "lean:AOCM.Motion.HasInitialState" (lean := "AOCM.Motion.HasInitialState") (autoDeps := true) (parent := "section-3")
`AOCM.Motion.HasInitialState`

Paper: [Definition 3.4 (Initial state of a configuration motion)](/chapter-3/#paper-3-4).
:::

:::theorem "lean:AOCM.EvolutionModel.configurationMotionEquiv_hasInitialState_iff" (lean := "AOCM.EvolutionModel.configurationMotionEquiv_hasInitialState_iff") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.configurationMotionEquiv_hasInitialState_iff`

Paper: [Definition 3.4 (Initial state of a configuration motion)](/chapter-3/#paper-3-4).
:::

:::definition "lean:AOCM.Motion.IsMaximal" (lean := "AOCM.Motion.IsMaximal") (autoDeps := true) (parent := "section-3")
`AOCM.Motion.IsMaximal`

Paper: [Definition 3.5 (Maximal configuration motion)](/chapter-3/#paper-3-5).
:::

:::theorem "lean:AOCM.EvolutionModel.configurationMotionEquiv_isMaximal_iff" (lean := "AOCM.EvolutionModel.configurationMotionEquiv_isMaximal_iff") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.configurationMotionEquiv_isMaximal_iff`

Paper: [Definition 3.5 (Maximal configuration motion)](/chapter-3/#paper-3-5).
:::

:::definition "lean:AOCM.Motion.Extends" (lean := "AOCM.Motion.Extends") (autoDeps := true) (parent := "section-3")
`AOCM.Motion.Extends`

Paper: [Definition 3.5 (Maximal configuration motion)](/chapter-3/#paper-3-5).
:::

:::theorem "lean:AOCM.EvolutionModel.existsUnique_maximal_configurationMotion" (lean := "AOCM.EvolutionModel.existsUnique_maximal_configurationMotion") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.existsUnique_maximal_configurationMotion`

Paper: [Theorem 3.6 (Unique maximal configuration motion)](/chapter-3/#paper-3-6).
:::

:::theorem "lean:AOCM.EvolutionModel.exists_maximal_configurationMotion_extending_all" (lean := "AOCM.EvolutionModel.exists_maximal_configurationMotion_extending_all") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.exists_maximal_configurationMotion_extending_all`

Paper: [Theorem 3.6 (Unique maximal configuration motion)](/chapter-3/#paper-3-6).
:::

:::theorem "lean:AOCM.MechanicalModel.maximalMotion_toEvolutionMotion" (lean := "AOCM.MechanicalModel.maximalMotion_toEvolutionMotion") (autoDeps := true) (parent := "section-3")
`AOCM.MechanicalModel.maximalMotion_toEvolutionMotion`

Paper: [Theorem 3.6 (Unique maximal configuration motion)](/chapter-3/#paper-3-6).
:::

:::theorem "lean:AOCM.MechanicalModel.maximalInterval_eq_evolution" (lean := "AOCM.MechanicalModel.maximalInterval_eq_evolution") (autoDeps := true) (parent := "section-3")
`AOCM.MechanicalModel.maximalInterval_eq_evolution`

Paper: [Theorem 3.6 (Unique maximal configuration motion)](/chapter-3/#paper-3-6).
:::

:::theorem "lean:AOCM.Norton.acceleration_continuous" (lean := "AOCM.Norton.acceleration_continuous") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.acceleration_continuous`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.not_locally_lipschitz" (lean := "AOCM.Norton.not_locally_lipschitz") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.not_locally_lipschitz`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.delayed_regular" (lean := "AOCM.Norton.delayed_regular") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.delayed_regular`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.delayed_equation" (lean := "AOCM.Norton.delayed_equation") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.delayed_equation`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.delayed_initial" (lean := "AOCM.Norton.delayed_initial") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.delayed_initial`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.distinct_delays" (lean := "AOCM.Norton.distinct_delays") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.distinct_delays`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.nonunique" (lean := "AOCM.Norton.nonunique") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.nonunique`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.deriv_delayed" (lean := "AOCM.Norton.deriv_delayed") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.deriv_delayed`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.deriv_deriv_delayed" (lean := "AOCM.Norton.deriv_deriv_delayed") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.deriv_deriv_delayed`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.exists_delayed_ne_of_isOpen" (lean := "AOCM.Norton.exists_delayed_ne_of_isOpen") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.exists_delayed_ne_of_isOpen`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.delayedState_isMIntegralCurve" (lean := "AOCM.Norton.delayedState_isMIntegralCurve") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.delayedState_isMIntegralCurve`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.delayedMotion_initial" (lean := "AOCM.Norton.delayedMotion_initial") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.delayedMotion_initial`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.evolutionField_nonunique" (lean := "AOCM.Norton.evolutionField_nonunique") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.evolutionField_nonunique`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.delayedState_not_eventuallyEq" (lean := "AOCM.Norton.delayedState_not_eventuallyEq") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.delayedState_not_eventuallyEq`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.evolutionField_not_hasLocalUniqueness" (lean := "AOCM.Norton.evolutionField_not_hasLocalUniqueness") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.evolutionField_not_hasLocalUniqueness`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.evolutionField_not_isC1" (lean := "AOCM.Norton.evolutionField_not_isC1") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.evolutionField_not_isC1`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.Norton.no_model_with_evolutionField" (lean := "AOCM.Norton.no_model_with_evolutionField") (autoDeps := true) (parent := "section-3")
`AOCM.Norton.no_model_with_evolutionField`

Paper: [Proposition 3.7 (Norton's dome (scalar extension): nonunique solutions)](/chapter-3/#paper-3-7).
:::

:::theorem "lean:AOCM.LowRegularity.coordinateField_continuous" (lean := "AOCM.LowRegularity.coordinateField_continuous") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.coordinateField_continuous`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.trajectory_hasDerivAt" (lean := "AOCM.LowRegularity.trajectory_hasDerivAt") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.trajectory_hasDerivAt`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.local_integralCurve_eq_trajectory" (lean := "AOCM.LowRegularity.local_integralCurve_eq_trajectory") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.local_integralCurve_eq_trajectory`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.globalMotion_initial" (lean := "AOCM.LowRegularity.globalMotion_initial") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.globalMotion_initial`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.globalMotion_unique" (lean := "AOCM.LowRegularity.globalMotion_unique") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.globalMotion_unique`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.continuous_wellPosed_not_isC1" (lean := "AOCM.LowRegularity.continuous_wellPosed_not_isC1") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.continuous_wellPosed_not_isC1`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.velocity_not_locally_lipschitz" (lean := "AOCM.LowRegularity.velocity_not_locally_lipschitz") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.velocity_not_locally_lipschitz`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.LowRegularity.velocity_not_locally_lipschitz_at_axis" (lean := "AOCM.LowRegularity.velocity_not_locally_lipschitz_at_axis") (autoDeps := true) (parent := "section-3")
`AOCM.LowRegularity.velocity_not_locally_lipschitz_at_axis`

Paper: [Example (Unique evolution without local Lipschitz continuity)](/chapter-3/#paper-3-ex1).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.trajectory_hasDerivAt" (lean := "AOCM.DiscontinuousEvolution.trajectory_hasDerivAt") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.trajectory_hasDerivAt`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.trajectory_contDiff" (lean := "AOCM.DiscontinuousEvolution.trajectory_contDiff") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.trajectory_contDiff`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.globalMotion_initial" (lean := "AOCM.DiscontinuousEvolution.globalMotion_initial") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.globalMotion_initial`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.globalMotion_unique" (lean := "AOCM.DiscontinuousEvolution.globalMotion_unique") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.globalMotion_unique`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.field_not_isContinuous" (lean := "AOCM.DiscontinuousEvolution.field_not_isContinuous") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.field_not_isContinuous`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.deterministic_not_continuous" (lean := "AOCM.DiscontinuousEvolution.deterministic_not_continuous") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.deterministic_not_continuous`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.rate_not_continuousAt_zero" (lean := "AOCM.DiscontinuousEvolution.rate_not_continuousAt_zero") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.rate_not_continuousAt_zero`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.coordinateField_not_continuousAt_axis" (lean := "AOCM.DiscontinuousEvolution.coordinateField_not_continuousAt_axis") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.coordinateField_not_continuousAt_axis`

Paper: [Example (Discontinuous field with unique classical motions)](/chapter-3/#paper-3-ex2).
:::

:::theorem "lean:AOCM.DiscontinuousEvolution.timeOne_not_continuous" (lean := "AOCM.DiscontinuousEvolution.timeOne_not_continuous") (autoDeps := true) (parent := "section-3")
`AOCM.DiscontinuousEvolution.timeOne_not_continuous`

Paper: [Example (Failure of continuous dependence)](/chapter-3/#paper-3-ex3).
:::

:::definition "lean:AOCM.EvolutionModel.IsComplete" (lean := "AOCM.EvolutionModel.IsComplete") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.IsComplete`

Paper: [Definition 3.8 (Completeness)](/chapter-3/#paper-3-8).
:::

:::theorem "lean:AOCM.EvolutionModel.isComplete_iff_global_motions" (lean := "AOCM.EvolutionModel.isComplete_iff_global_motions") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.isComplete_iff_global_motions`

Paper: [Definition 3.8 (Completeness)](/chapter-3/#paper-3-8).
:::

:::theorem "lean:AOCM.EvolutionModel.isConfigurationComplete_iff_isComplete" (lean := "AOCM.EvolutionModel.isConfigurationComplete_iff_isComplete") (autoDeps := true) (parent := "section-3")
`AOCM.EvolutionModel.isConfigurationComplete_iff_isComplete`

Paper: [Definition 3.8 (Completeness)](/chapter-3/#paper-3-8).
:::

:::theorem "lean:AOCM.MechanicalModel.isComplete_iff_evolutionComplete" (lean := "AOCM.MechanicalModel.isComplete_iff_evolutionComplete") (autoDeps := true) (parent := "section-3")
`AOCM.MechanicalModel.isComplete_iff_evolutionComplete`

Paper: [Definition 3.8 (Completeness)](/chapter-3/#paper-3-8), [Proposition 12.7 (Completeness (simple pendulum))](/chapter-12/#paper-12-7).
:::

:::theorem "lean:AOCM.Blowup.exists_smooth_incomplete_model" (lean := "AOCM.Blowup.exists_smooth_incomplete_model") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.exists_smooth_incomplete_model`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.history_equation" (lean := "AOCM.Blowup.history_equation") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.history_equation`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.motion_initialState" (lean := "AOCM.Blowup.motion_initialState") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.motion_initialState`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.motion_position" (lean := "AOCM.Blowup.motion_position") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.motion_position`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.scalar_tendsto_atTop" (lean := "AOCM.Blowup.scalar_tendsto_atTop") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.scalar_tendsto_atTop`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.no_continuous_extension" (lean := "AOCM.Blowup.no_continuous_extension") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.no_continuous_extension`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.motion_maximal" (lean := "AOCM.Blowup.motion_maximal") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.motion_maximal`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::

:::theorem "lean:AOCM.Blowup.maximal_interval" (lean := "AOCM.Blowup.maximal_interval") (autoDeps := true) (parent := "section-3")
`AOCM.Blowup.maximal_interval`

Paper: [Example (Finite-time blow-up: smooth incomplete dynamics)](/chapter-3/#paper-3-ex4).
:::
