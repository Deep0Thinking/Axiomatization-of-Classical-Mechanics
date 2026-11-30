import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "A. Supporting Geometry and Analysis" =>
%%%
tag := "formal-a"
number := false
%%%

:::group "section-A"
Supporting Geometry and Analysis
:::

:::theorem "lean:AOCM.ConfigurationChart.acceleration_transform" (lean := "AOCM.ConfigurationChart.acceleration_transform") (autoDeps := true) (parent := "section-A")
`AOCM.ConfigurationChart.acceleration_transform`

Paper: [Proposition A.1 (Coordinate covariance: transformation of acceleration)](/chapter-a/#paper-A-1).
:::

:::theorem "lean:AOCM.ConfigurationChart.transition_state" (lean := "AOCM.ConfigurationChart.transition_state") (autoDeps := true) (parent := "section-A")
`AOCM.ConfigurationChart.transition_state`

Paper: [Proposition A.1 (Coordinate covariance: transformation of acceleration)](/chapter-a/#paper-A-1).
:::

:::theorem "lean:AOCM.Coordinates.transition_fderiv" (lean := "AOCM.Coordinates.transition_fderiv") (autoDeps := true) (parent := "section-A")
`AOCM.Coordinates.transition_fderiv`

Paper: [Proposition A.1 (Coordinate covariance: transformation of acceleration)](/chapter-a/#paper-A-1).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateDerivative_change" (lean := "AOCM.ConfigurationChart.stateDerivative_change") (autoDeps := true) (parent := "section-A")
`AOCM.ConfigurationChart.stateDerivative_change`

Paper: [Proposition A.1 (Coordinate covariance: transformation of acceleration)](/chapter-a/#paper-A-1).
:::

:::theorem "lean:AOCM.CoordinateLawCover.existsUnique_law" (lean := "AOCM.CoordinateLawCover.existsUnique_law") (autoDeps := true) (parent := "section-A")
`AOCM.CoordinateLawCover.existsUnique_law`

Paper: [Proposition A.2 (Gluing second-order fields)](/chapter-a/#paper-A-2).
:::

:::theorem "lean:AOCM.CoordinateLawCover.law_acceleration" (lean := "AOCM.CoordinateLawCover.law_acceleration") (autoDeps := true) (parent := "section-A")
`AOCM.CoordinateLawCover.law_acceleration`

Paper: [Proposition A.2 (Gluing second-order fields)](/chapter-a/#paper-A-2).
:::

:::theorem "lean:AOCM.CoordinateLawCover.compatible_iff_existsUnique_law" (lean := "AOCM.CoordinateLawCover.compatible_iff_existsUnique_law") (autoDeps := true) (parent := "section-A")
`AOCM.CoordinateLawCover.compatible_iff_existsUnique_law`

Paper: [Proposition A.2 (Gluing second-order fields)](/chapter-a/#paper-A-2).
:::

:::theorem "lean:AOCM.CoordinateLawCover.ofLaw_reconstruct" (lean := "AOCM.CoordinateLawCover.ofLaw_reconstruct") (autoDeps := true) (parent := "section-A")
`AOCM.CoordinateLawCover.ofLaw_reconstruct`

Paper: [Proposition A.2 (Gluing second-order fields)](/chapter-a/#paper-A-2).
:::

:::theorem "lean:AOCM.ReferenceConnection.lawAcceleration_components" (lean := "AOCM.ReferenceConnection.lawAcceleration_components") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.lawAcceleration_components`

Paper: [Proposition A.3 (Local formula for covariant acceleration)](/chapter-a/#paper-A-3).
:::

:::theorem "lean:AOCM.ReferenceConnection.lawAcceleration_coordinate_components" (lean := "AOCM.ReferenceConnection.lawAcceleration_coordinate_components") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.lawAcceleration_coordinate_components`

Paper: [Proposition A.3 (Local formula for covariant acceleration)](/chapter-a/#paper-A-3).
:::

:::theorem "lean:AOCM.ReferenceConnection.localLawAcceleration_overlap" (lean := "AOCM.ReferenceConnection.localLawAcceleration_overlap") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.localLawAcceleration_overlap`

Paper: [Proposition A.3 (Local formula for covariant acceleration)](/chapter-a/#paper-A-3).
:::

:::theorem "lean:AOCM.ReferenceConnection.lawAcceleration_contMDiff" (lean := "AOCM.ReferenceConnection.lawAcceleration_contMDiff") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.lawAcceleration_contMDiff`

Paper: [Proposition A.4 (Regularity of covariant field acceleration)](/chapter-a/#paper-A-4).
:::

:::theorem "lean:AOCM.ReferenceConnection.lawAcceleration_on_motion" (lean := "AOCM.ReferenceConnection.lawAcceleration_on_motion") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.lawAcceleration_on_motion`

Paper: [Proposition A.5 (Covariant acceleration along a motion)](/chapter-a/#paper-A-5).
:::

:::theorem "lean:AOCM.ConfigurationChart.motion_acceleration_eq_local" (lean := "AOCM.ConfigurationChart.motion_acceleration_eq_local") (autoDeps := true) (parent := "section-A")
`AOCM.ConfigurationChart.motion_acceleration_eq_local`

Paper: [Proposition A.5 (Covariant acceleration along a motion)](/chapter-a/#paper-A-5).
:::

:::definition "lean:AOCM.EvolutionField.HasUniformLocalExistence" (lean := "AOCM.EvolutionField.HasUniformLocalExistence") (autoDeps := true) (parent := "section-A")
`AOCM.EvolutionField.HasUniformLocalExistence`

Paper: [Definition A.6 (Uniform local existence)](/chapter-a/#paper-A-6).
:::

:::definition "lean:AOCM.EvolutionField.hasLocalExistence_of_uniform" (lean := "AOCM.EvolutionField.hasLocalExistence_of_uniform") (autoDeps := true) (parent := "section-A")
`AOCM.EvolutionField.hasLocalExistence_of_uniform`

Paper: [Definition A.6 (Uniform local existence)](/chapter-a/#paper-A-6).
:::

:::theorem "lean:AOCM.exists_uniform_coordinate_curves" (lean := "AOCM.exists_uniform_coordinate_curves") (autoDeps := true) (parent := "section-A")
`AOCM.exists_uniform_coordinate_curves`

Paper: [Proposition A.7 (Uniform local existence (\(C^1\) fields))](/chapter-a/#paper-A-7).
:::

:::theorem "lean:AOCM.exists_uniform_manifold_curves" (lean := "AOCM.exists_uniform_manifold_curves") (autoDeps := true) (parent := "section-A")
`AOCM.exists_uniform_manifold_curves`

Paper: [Proposition A.7 (Uniform local existence (\(C^1\) fields))](/chapter-a/#paper-A-7).
:::

:::theorem "lean:AOCM.exists_uniform_curves_on_compact" (lean := "AOCM.exists_uniform_curves_on_compact") (autoDeps := true) (parent := "section-A")
`AOCM.exists_uniform_curves_on_compact`

Paper: [Proposition A.7 (Uniform local existence (\(C^1\) fields))](/chapter-a/#paper-A-7).
:::

:::theorem "lean:AOCM.EvolutionModel.Motion.escapes_compact_at_upper_bound" (lean := "AOCM.EvolutionModel.Motion.escapes_compact_at_upper_bound") (autoDeps := true) (parent := "section-A")
`AOCM.EvolutionModel.Motion.escapes_compact_at_upper_bound`

Paper: [Proposition A.8 (Continuation criterion: escape from compact subsets)](/chapter-a/#paper-A-8).
:::

:::theorem "lean:AOCM.EvolutionModel.Motion.escapes_compact_at_lower_bound" (lean := "AOCM.EvolutionModel.Motion.escapes_compact_at_lower_bound") (autoDeps := true) (parent := "section-A")
`AOCM.EvolutionModel.Motion.escapes_compact_at_lower_bound`

Paper: [Proposition A.8 (Continuation criterion: escape from compact subsets)](/chapter-a/#paper-A-8).
:::

:::theorem "lean:AOCM.EvolutionModel.Motion.escapes_compact_near_sup" (lean := "AOCM.EvolutionModel.Motion.escapes_compact_near_sup") (autoDeps := true) (parent := "section-A")
`AOCM.EvolutionModel.Motion.escapes_compact_near_sup`

Paper: [Proposition A.8 (Continuation criterion: escape from compact subsets)](/chapter-a/#paper-A-8).
:::

:::theorem "lean:AOCM.EvolutionModel.Motion.escapes_compact_near_inf" (lean := "AOCM.EvolutionModel.Motion.escapes_compact_near_inf") (autoDeps := true) (parent := "section-A")
`AOCM.EvolutionModel.Motion.escapes_compact_near_inf`

Paper: [Proposition A.8 (Continuation criterion: escape from compact subsets)](/chapter-a/#paper-A-8).
:::

:::theorem "lean:AOCM.NewtonianModel.general_kinetic_balance" (lean := "AOCM.NewtonianModel.general_kinetic_balance") (autoDeps := true) (parent := "section-A")
`AOCM.NewtonianModel.general_kinetic_balance`

Paper: [Proposition A.9 (Kinetic-energy balance (general connection))](/chapter-a/#paper-A-9).
:::

:::theorem "lean:AOCM.ReferenceConnection.metricDerivative_product_rule" (lean := "AOCM.ReferenceConnection.metricDerivative_product_rule") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.metricDerivative_product_rule`

Paper: [Proposition A.9 (Kinetic-energy balance (general connection))](/chapter-a/#paper-A-9).
:::

:::theorem "lean:AOCM.ReferenceConnection.metricDerivative_eq_extend" (lean := "AOCM.ReferenceConnection.metricDerivative_eq_extend") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.metricDerivative_eq_extend`

Paper: [Proposition A.9 (Kinetic-energy balance (general connection))](/chapter-a/#paper-A-9).
:::

:::theorem "lean:AOCM.ReferenceConnection.metricDerivative_eq_zero_iff" (lean := "AOCM.ReferenceConnection.metricDerivative_eq_zero_iff") (autoDeps := true) (parent := "section-A")
`AOCM.ReferenceConnection.metricDerivative_eq_zero_iff`

Paper: [Proposition A.9 (Kinetic-energy balance (general connection))](/chapter-a/#paper-A-9).
:::

:::theorem "lean:AOCM.MassMetric.general_kinetic_rate" (lean := "AOCM.MassMetric.general_kinetic_rate") (autoDeps := true) (parent := "section-A")
`AOCM.MassMetric.general_kinetic_rate`

Paper: [Proposition A.9 (Kinetic-energy balance (general connection))](/chapter-a/#paper-A-9).
:::

:::theorem "lean:AOCM.MassMetric.general_work_energy_on_motion" (lean := "AOCM.MassMetric.general_work_energy_on_motion") (autoDeps := true) (parent := "section-A")
`AOCM.MassMetric.general_work_energy_on_motion`

Paper: [Proposition A.9 (Kinetic-energy balance (general connection))](/chapter-a/#paper-A-9).
:::
