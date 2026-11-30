import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "2. Evolution Models and Configuration Motions" =>
%%%
tag := "formal-2"
number := false
%%%

:::group "section-2"
Evolution Models and Configuration Motions
:::

:::definition "lean:AOCM.EvolutionField" (lean := "AOCM.EvolutionField") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField`

Paper: [Definition 2.1 (Evolution field)](/chapter-2/#paper-2-1).
:::

:::definition "lean:AOCM.EvolutionField.SatisfiesEquation" (lean := "AOCM.EvolutionField.SatisfiesEquation") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.SatisfiesEquation`

Paper: [Definition 2.2 (Evolution equation)](/chapter-2/#paper-2-2).
:::

:::definition "lean:AOCM.EvolutionField.HasLocalExistence" (lean := "AOCM.EvolutionField.HasLocalExistence") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.HasLocalExistence`

Paper: [Definition 2.3 (Local existence)](/chapter-2/#paper-2-3).
:::

:::theorem "lean:AOCM.EvolutionField.exists_motion_through" (lean := "AOCM.EvolutionField.exists_motion_through") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.exists_motion_through`

Paper: [Definition 2.3 (Local existence)](/chapter-2/#paper-2-3).
:::

:::theorem "lean:AOCM.EvolutionField.hasLocalExistence_iff" (lean := "AOCM.EvolutionField.hasLocalExistence_iff") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.hasLocalExistence_iff`

Paper: [Definition 2.3 (Local existence)](/chapter-2/#paper-2-3).
:::

:::theorem "lean:AOCM.EvolutionField.exists_motion_of_integralCurveAt" (lean := "AOCM.EvolutionField.exists_motion_of_integralCurveAt") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.exists_motion_of_integralCurveAt`

Paper: [Definition 2.3 (Local existence)](/chapter-2/#paper-2-3).
:::

:::definition "lean:AOCM.EvolutionField.HasLocalUniqueness" (lean := "AOCM.EvolutionField.HasLocalUniqueness") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.HasLocalUniqueness`

Paper: [Definition 2.4 (Local uniqueness)](/chapter-2/#paper-2-4).
:::

:::theorem "lean:AOCM.EvolutionModel.Motion.eq_on_overlap" (lean := "AOCM.EvolutionModel.Motion.eq_on_overlap") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.Motion.eq_on_overlap`

Paper: [Definition 2.4 (Local uniqueness)](/chapter-2/#paper-2-4), [Theorem 2.9 (Picard–Lindelöf: local existence and uniqueness)](/chapter-2/#paper-2-9), [Theorem 2.10 (Local existence and uniqueness (\(C^1\) fields))](/chapter-2/#paper-2-10).
:::

:::theorem "lean:AOCM.EvolutionField.hasLocalUniqueness_iff" (lean := "AOCM.EvolutionField.hasLocalUniqueness_iff") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.hasLocalUniqueness_iff`

Paper: [Definition 2.4 (Local uniqueness)](/chapter-2/#paper-2-4).
:::

:::definition "lean:AOCM.EvolutionModel" (lean := "AOCM.EvolutionModel") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel`

Paper: [Definition 2.5 (Evolution model)](/chapter-2/#paper-2-5).
:::

:::definition "lean:AOCM.EvolutionModelOn" (lean := "AOCM.EvolutionModelOn") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModelOn`

Paper: [Definition 2.5 (Evolution model)](/chapter-2/#paper-2-5).
:::

:::definition "lean:AOCM.EvolutionField.IsLocallyDeterministic" (lean := "AOCM.EvolutionField.IsLocallyDeterministic") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.IsLocallyDeterministic`

Paper: [Definition 2.5 (Evolution model)](/chapter-2/#paper-2-5).
:::

:::definition "lean:AOCM.EvolutionModel.Motion" (lean := "AOCM.EvolutionModel.Motion") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.Motion`

Paper: [Definition 2.6 (Evolution motion)](/chapter-2/#paper-2-6).
:::

:::definition "lean:AOCM.EvolutionModel.IsMotion" (lean := "AOCM.EvolutionModel.IsMotion") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.IsMotion`

Paper: [Definition 2.6 (Evolution motion)](/chapter-2/#paper-2-6).
:::

:::theorem "lean:AOCM.EvolutionField.time_eq_initial_add_interval" (lean := "AOCM.EvolutionField.time_eq_initial_add_interval") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.time_eq_initial_add_interval`

Paper: [Proposition 2.7 (Clock identity)](/chapter-2/#paper-2-7).
:::

:::definition "lean:AOCM.EvolutionField.IsLocallyLipschitz" (lean := "AOCM.EvolutionField.IsLocallyLipschitz") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.IsLocallyLipschitz`

Paper: [Definition 2.8 (Local Lipschitz regularity (time–state charts))](/chapter-2/#paper-2-8).
:::

:::theorem "lean:AOCM.EvolutionField.locallyWellPosed_of_isLocallyLipschitz" (lean := "AOCM.EvolutionField.locallyWellPosed_of_isLocallyLipschitz") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.locallyWellPosed_of_isLocallyLipschitz`

Paper: [Theorem 2.9 (Picard–Lindelöf: local existence and uniqueness)](/chapter-2/#paper-2-9).
:::

:::theorem "lean:AOCM.exists_uniform_manifold_curves_of_localLipschitz" (lean := "AOCM.exists_uniform_manifold_curves_of_localLipschitz") (autoDeps := true) (parent := "section-2")
`AOCM.exists_uniform_manifold_curves_of_localLipschitz`

Paper: [Theorem 2.9 (Picard–Lindelöf: local existence and uniqueness)](/chapter-2/#paper-2-9).
:::

:::theorem "lean:AOCM.isMIntegralCurveAt_eventuallyEq_of_localLipschitz" (lean := "AOCM.isMIntegralCurveAt_eventuallyEq_of_localLipschitz") (autoDeps := true) (parent := "section-2")
`AOCM.isMIntegralCurveAt_eventuallyEq_of_localLipschitz`

Paper: [Theorem 2.9 (Picard–Lindelöf: local existence and uniqueness)](/chapter-2/#paper-2-9).
:::

:::theorem "lean:AOCM.EvolutionModel.exists_motion_through" (lean := "AOCM.EvolutionModel.exists_motion_through") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.exists_motion_through`

Paper: [Theorem 2.9 (Picard–Lindelöf: local existence and uniqueness)](/chapter-2/#paper-2-9), [Theorem 2.10 (Local existence and uniqueness (\(C^1\) fields))](/chapter-2/#paper-2-10).
:::

:::theorem "lean:AOCM.EvolutionField.locallyWellPosed_of_contMDiff" (lean := "AOCM.EvolutionField.locallyWellPosed_of_contMDiff") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.locallyWellPosed_of_contMDiff`

Paper: [Theorem 2.10 (Local existence and uniqueness (\(C^1\) fields))](/chapter-2/#paper-2-10).
:::

:::definition "lean:AOCM.EvolutionField.IsSecondOrder" (lean := "AOCM.EvolutionField.IsSecondOrder") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.IsSecondOrder`

Paper: [Definition 2.11 (Second-order vector field)](/chapter-2/#paper-2-11).
:::

:::definition "lean:AOCM.EvolutionModel.IsSecondOrder" (lean := "AOCM.EvolutionModel.IsSecondOrder") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.IsSecondOrder`

Paper: [Definition 2.11 (Second-order vector field)](/chapter-2/#paper-2-11).
:::

:::definition "lean:AOCM.SecondOrderField" (lean := "AOCM.SecondOrderField") (autoDeps := true) (parent := "section-2")
`AOCM.SecondOrderField`

Paper: [Definition 2.11 (Second-order vector field)](/chapter-2/#paper-2-11).
:::

:::definition "lean:AOCM.ConfigurationChart" (lean := "AOCM.ConfigurationChart") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::definition "lean:AOCM.ConfigurationChart.stateChart" (lean := "AOCM.ConfigurationChart.stateChart") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateChart`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateChart_apply" (lean := "AOCM.ConfigurationChart.stateChart_apply") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateChart_apply`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateChart_target" (lean := "AOCM.ConfigurationChart.stateChart_target") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateChart_target`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateChart_smooth" (lean := "AOCM.ConfigurationChart.stateChart_smooth") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateChart_smooth`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateChart_symm_smooth" (lean := "AOCM.ConfigurationChart.stateChart_symm_smooth") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateChart_symm_smooth`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateChart_derivative_injective" (lean := "AOCM.ConfigurationChart.stateChart_derivative_injective") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateChart_derivative_injective`

Paper: [Definition 2.12 (Induced state coordinates)](/chapter-2/#paper-2-12).
:::

:::theorem "lean:AOCM.ConfigurationChart.secondOrder_iff_coordinate_accelerations" (lean := "AOCM.ConfigurationChart.secondOrder_iff_coordinate_accelerations") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.secondOrder_iff_coordinate_accelerations`

Paper: [Proposition 2.13 (Coordinate characterization of second-order fields)](/chapter-2/#paper-2-13).
:::

:::theorem "lean:AOCM.ConfigurationChart.existsUnique_acceleration" (lean := "AOCM.ConfigurationChart.existsUnique_acceleration") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.existsUnique_acceleration`

Paper: [Proposition 2.13 (Coordinate characterization of second-order fields)](/chapter-2/#paper-2-13).
:::

:::theorem "lean:AOCM.ConfigurationChart.coordinateField_contMDiff" (lean := "AOCM.ConfigurationChart.coordinateField_contMDiff") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.coordinateField_contMDiff`

Paper: [Proposition 2.13 (Coordinate characterization of second-order fields)](/chapter-2/#paper-2-13).
:::

:::definition "lean:AOCM.EvolutionModel.IsConfigurationMotion" (lean := "AOCM.EvolutionModel.IsConfigurationMotion") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.IsConfigurationMotion`

Paper: [Definition 2.14 (Configuration motion)](/chapter-2/#paper-2-14).
:::

:::definition "lean:AOCM.EvolutionModel.ConfigurationMotion" (lean := "AOCM.EvolutionModel.ConfigurationMotion") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.ConfigurationMotion`

Paper: [Definition 2.14 (Configuration motion)](/chapter-2/#paper-2-14).
:::

:::theorem "lean:AOCM.EvolutionModelOn.isConfigurationMotion_iff" (lean := "AOCM.EvolutionModelOn.isConfigurationMotion_iff") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModelOn.isConfigurationMotion_iff`

Paper: [Definition 2.14 (Configuration motion)](/chapter-2/#paper-2-14).
:::

:::theorem "lean:AOCM.EvolutionModel.configurationMotionEquiv_stateHistory" (lean := "AOCM.EvolutionModel.configurationMotionEquiv_stateHistory") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.configurationMotionEquiv_stateHistory`

Paper: [Proposition 2.15 (Configuration–evolution motion correspondence)](/chapter-2/#paper-2-15).
:::

:::theorem "lean:AOCM.EvolutionModel.configurationMotionEquiv_configurationMotionOfStateMotion" (lean := "AOCM.EvolutionModel.configurationMotionEquiv_configurationMotionOfStateMotion") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.configurationMotionEquiv_configurationMotionOfStateMotion`

Paper: [Proposition 2.15 (Configuration–evolution motion correspondence)](/chapter-2/#paper-2-15).
:::

:::theorem "lean:AOCM.EvolutionModel.configurationMotionOfStateMotion_configurationMotionEquiv" (lean := "AOCM.EvolutionModel.configurationMotionOfStateMotion_configurationMotionEquiv") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.configurationMotionOfStateMotion_configurationMotionEquiv`

Paper: [Proposition 2.15 (Configuration–evolution motion correspondence)](/chapter-2/#paper-2-15).
:::

:::theorem "lean:AOCM.EvolutionModel.existsUnique_configurationMotion" (lean := "AOCM.EvolutionModel.existsUnique_configurationMotion") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.existsUnique_configurationMotion`

Paper: [Proposition 2.15 (Configuration–evolution motion correspondence)](/chapter-2/#paper-2-15).
:::

:::theorem "lean:AOCM.EvolutionModel.configurationMotionEquiv_extends_iff" (lean := "AOCM.EvolutionModel.configurationMotionEquiv_extends_iff") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.configurationMotionEquiv_extends_iff`

Paper: [Proposition 2.15 (Configuration–evolution motion correspondence)](/chapter-2/#paper-2-15), [Definition 3.5 (Maximal configuration motion)](/chapter-3/#paper-3-5).
:::

:::theorem "lean:AOCM.ConfigurationChart.isMotion_iff_coordinate_equation" (lean := "AOCM.ConfigurationChart.isMotion_iff_coordinate_equation") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.isMotion_iff_coordinate_equation`

Paper: [Proposition 2.16 (Equation of motion (coordinate form))](/chapter-2/#paper-2-16).
:::

:::theorem "lean:AOCM.ConfigurationChart.stateHistory_derivative" (lean := "AOCM.ConfigurationChart.stateHistory_derivative") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.stateHistory_derivative`

Paper: [Proposition 2.16 (Equation of motion (coordinate form))](/chapter-2/#paper-2-16).
:::

:::theorem "lean:AOCM.ConfigurationChart.coordinateHistory_state" (lean := "AOCM.ConfigurationChart.coordinateHistory_state") (autoDeps := true) (parent := "section-2")
`AOCM.ConfigurationChart.coordinateHistory_state`

Paper: [Proposition 2.16 (Equation of motion (coordinate form))](/chapter-2/#paper-2-16).
:::

:::theorem "lean:AOCM.IntervalCoordinates.exponential_chart_smooth" (lean := "AOCM.IntervalCoordinates.exponential_chart_smooth") (autoDeps := true) (parent := "section-2")
`AOCM.IntervalCoordinates.exponential_chart_smooth`

Paper: [Example (Coordinate covariance: one motion in two coordinates)](/chapter-2/#paper-2-ex1).
:::

:::theorem "lean:AOCM.IntervalCoordinates.exponential_velocity" (lean := "AOCM.IntervalCoordinates.exponential_velocity") (autoDeps := true) (parent := "section-2")
`AOCM.IntervalCoordinates.exponential_velocity`

Paper: [Example (Coordinate covariance: one motion in two coordinates)](/chapter-2/#paper-2-ex1).
:::

:::theorem "lean:AOCM.IntervalCoordinates.exponential_acceleration" (lean := "AOCM.IntervalCoordinates.exponential_acceleration") (autoDeps := true) (parent := "section-2")
`AOCM.IntervalCoordinates.exponential_acceleration`

Paper: [Example (Coordinate covariance: one motion in two coordinates)](/chapter-2/#paper-2-ex1).
:::

:::theorem "lean:AOCM.IntervalCoordinates.exponential_free_iff" (lean := "AOCM.IntervalCoordinates.exponential_free_iff") (autoDeps := true) (parent := "section-2")
`AOCM.IntervalCoordinates.exponential_free_iff`

Paper: [Example (Coordinate covariance: one motion in two coordinates)](/chapter-2/#paper-2-ex1).
:::

:::theorem "lean:AOCM.IntervalCoordinates.identity_acceleration" (lean := "AOCM.IntervalCoordinates.identity_acceleration") (autoDeps := true) (parent := "section-2")
`AOCM.IntervalCoordinates.identity_acceleration`

Paper: [Example (Coordinate covariance: one motion in two coordinates)](/chapter-2/#paper-2-ex1).
:::

:::theorem "lean:AOCM.IntervalCoordinates.identity_exponential_acceleration" (lean := "AOCM.IntervalCoordinates.identity_exponential_acceleration") (autoDeps := true) (parent := "section-2")
`AOCM.IntervalCoordinates.identity_exponential_acceleration`

Paper: [Example (Coordinate covariance: one motion in two coordinates)](/chapter-2/#paper-2-ex1).
:::

:::definition "lean:AOCM.MotionSpecification.Realizes" (lean := "AOCM.MotionSpecification.Realizes") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes`

Paper: [Definition 2.17 (Evolution realization)](/chapter-2/#paper-2-17).
:::

:::definition "lean:AOCM.EvolutionModel.Realizes" (lean := "AOCM.EvolutionModel.Realizes") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.Realizes`

Paper: [Definition 2.17 (Evolution realization)](/chapter-2/#paper-2-17).
:::

:::definition "lean:AOCM.MotionSpecification.RealizedBy" (lean := "AOCM.MotionSpecification.RealizedBy") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.RealizedBy`

Paper: [Definition 2.17 (Evolution realization)](/chapter-2/#paper-2-17).
:::

:::definition "lean:AOCM.RealizationRelation" (lean := "AOCM.RealizationRelation") (autoDeps := true) (parent := "section-2")
`AOCM.RealizationRelation`

Paper: [Definition 2.17 (Evolution realization)](/chapter-2/#paper-2-17).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.existsUnique_history" (lean := "AOCM.MotionSpecification.Realizes.existsUnique_history") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes.existsUnique_history`

Paper: [Proposition 2.18 (Evolution realization: exact motion correspondence)](/chapter-2/#paper-2-18).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.motionEquiv_bijective" (lean := "AOCM.MotionSpecification.Realizes.motionEquiv_bijective") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes.motionEquiv_bijective`

Paper: [Proposition 2.18 (Evolution realization: exact motion correspondence)](/chapter-2/#paper-2-18).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.motionEquiv_curve" (lean := "AOCM.MotionSpecification.Realizes.motionEquiv_curve") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes.motionEquiv_curve`

Paper: [Proposition 2.18 (Evolution realization: exact motion correspondence)](/chapter-2/#paper-2-18).
:::

:::theorem "lean:AOCM.EvolutionModel.Realizes.motionEquiv_curve" (lean := "AOCM.EvolutionModel.Realizes.motionEquiv_curve") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.Realizes.motionEquiv_curve`

Paper: [Proposition 2.18 (Evolution realization: exact motion correspondence)](/chapter-2/#paper-2-18).
:::

:::theorem "lean:AOCM.EvolutionModel.Realizes.existsUnique_history" (lean := "AOCM.EvolutionModel.Realizes.existsUnique_history") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionModel.Realizes.existsUnique_history`

Paper: [Proposition 2.18 (Evolution realization: exact motion correspondence)](/chapter-2/#paper-2-18).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.ofMotionEquiv" (lean := "AOCM.MotionSpecification.Realizes.ofMotionEquiv") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes.ofMotionEquiv`

Paper: [Proposition 2.19 (Evolution realization: motion criterion)](/chapter-2/#paper-2-19).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.isMotion_iff_exists_lift" (lean := "AOCM.MotionSpecification.Realizes.isMotion_iff_exists_lift") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes.isMotion_iff_exists_lift`

Paper: [Proposition 2.19 (Evolution realization: motion criterion)](/chapter-2/#paper-2-19).
:::

:::theorem "lean:AOCM.EvolutionField.eq_iff_same_motions" (lean := "AOCM.EvolutionField.eq_iff_same_motions") (autoDeps := true) (parent := "section-2")
`AOCM.EvolutionField.eq_iff_same_motions`

Paper: [Proposition 2.20 (All local motions determine the law)](/chapter-2/#paper-2-20).
:::

:::theorem "lean:AOCM.MotionSpecification.Realizes.field_unique" (lean := "AOCM.MotionSpecification.Realizes.field_unique") (autoDeps := true) (parent := "section-2")
`AOCM.MotionSpecification.Realizes.field_unique`

Paper: [Proposition 2.21 (Evolution realization: uniqueness of the field)](/chapter-2/#paper-2-21).
:::
