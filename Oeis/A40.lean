/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
This file is a copy of FormalConjectures/OEIS/40.lean from
https://github.com/google-deepmind/formal-conjectures
at commit f606af160664c5a10952e9a957b100a1cd45bbeb, changed by
tools/import_oeis.py of this repository, and in no other way: its import of FormalConjecturesUtil is
an import of Mathlib, an import of another OEIS file is an import of this goal's copy of it, the
attribute entries category, AMS, formal_proof and question are dropped, the line that sets the
option linter.style.formal_proof_palomar is dropped, and every comment and docstring after the
licence header is dropped. No statement is changed.
-/

module

public import Mathlib

@[expose] public section

namespace OeisA40

noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => Nat.nth Nat.Prime n'

theorem a_0 : a 0 = 0 := by rfl

theorem a_1 : a 1 = 2 := by
  change Nat.nth Nat.Prime 0 = 2
  exact Nat.nth_prime_zero_eq_two

theorem a_2 : a 2 = 3 := by
  change Nat.nth Nat.Prime 1 = 3
  exact Nat.nth_prime_one_eq_three

theorem a_3 : a 3 = 5 := by
  change Nat.nth Nat.Prime 2 = 5
  exact Nat.nth_prime_two_eq_five

theorem a_4 : a 4 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  exact Nat.nth_prime_three_eq_seven

theorem conjecture (n : ℕ) (hn : 0 < n) :
    Real.log (Real.log (a (n + 1) : ℝ)) - Real.log (Real.log (a n : ℝ)) < 1 / (n : ℝ) := by
  sorry

end OeisA40
