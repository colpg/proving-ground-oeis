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
This file is a copy of FormalConjectures/OEIS/67599.lean from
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

namespace OeisA67599

def concatenateNats (a b : ℕ) : ℕ :=
  a * (10 ^ (Nat.digits 10 b).length) + b

def a (n : ℕ) : ℕ :=
  if n < 2 then 0
  else
    let factors : List ℕ := n.primeFactorsList.dedup
    let flat_list : List ℕ := factors.flatMap fun p ↦ [p, n.primeFactorsList.count p]
    flat_list.foldl concatenateNats 0

theorem a_2 : a 2 = 21 := by
  decide +kernel

theorem a_3 : a 3 = 31 := by
  decide +kernel

theorem a_4 : a 4 = 22 := by
  decide +kernel

theorem a_5 : a 5 = 51 := by
  decide +kernel

theorem a_6 : a 6 = 2131 := by
  decide +kernel

theorem conjecture :
    ∃ n : ℕ, 2 ≤ n ∧ a n = n := by
  sorry

end OeisA67599
