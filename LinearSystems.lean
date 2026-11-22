/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.JordanForm
import LinearSystems.Foundations.Integrals
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability
import LinearSystems.Stability.BIBO
import LinearSystems.Structure.Duality
import LinearSystems.Structure.CanonicalForms
import LinearSystems.Structure.Kalman
import LinearSystems.Structure.Stabilizability
import LinearSystems.Structure.Realization
import LinearSystems.Structure.BalancedTruncation
import LinearSystems.Foundations.OperatorNorm
import LinearSystems.Foundations.InnerProduct
import LinearSystems.Foundations.LinearMaps
import LinearSystems.Foundations.SVD
import LinearSystems.Model.LTI
import LinearSystems.Model.DT
import LinearSystems.Model.Linearization
import LinearSystems.Model.System
import LinearSystems.Foundations.MatrixFunction
import LinearSystems.Foundations.LinearODE
import LinearSystems.Foundations.ODEContinuation
import LinearSystems.Model.Sampled
import LinearSystems.Model.PhasePortrait
import LinearSystems.Model.LTV
import LinearSystems.Model.LTVExamples
import LinearSystems.Stability.Lyapunov
import LinearSystems.Stability.LaSalle
import LinearSystems.Stability.Chetaev
import LinearSystems.Stability.Inertia
import LinearSystems.Stability.LyapunovSolutions
import LinearSystems.Stability.LTI
import LinearSystems.Stability.LTV
import LinearSystems.Feedback.StateFeedback
import LinearSystems.Estimation.Observers
import LinearSystems.Feedback.OutputFeedback
import LinearSystems.Feedback.OutputRegulation
import LinearSystems.OptimalControl.LQRFinite
import LinearSystems.OptimalControl.Riccati
import LinearSystems.OptimalControl.LQRInfinite
import LinearSystems.OptimalControl.ScalarMatrix
import LinearSystems.OptimalControl.LQRContinuous
import LinearSystems.Foundations.Probability
import LinearSystems.Foundations.Numerics
import LinearSystems.OptimalControl.LQStochastic
import LinearSystems.Estimation.LinearEstimation
import LinearSystems.Estimation.KalmanFilter
import LinearSystems.OptimalControl.LQG

/-!
# LinearSystems

A Lean library for linear systems theory, organized by topic (see LIBRARY.md). The book
formalization lives in `LinearSystemsBook`.
-/
