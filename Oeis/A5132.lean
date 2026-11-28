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
This file is a copy of FormalConjectures/OEIS/5132.lean from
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

namespace OeisA5132

def nextTerm (previous : List ℕ) (step : ℕ) : ℕ :=
  let current := previous.getLastD 0
  if step < current ∧ current - step ∉ previous then current - step else current + step

def sequencePrefix : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
      let previous := sequencePrefix n
      previous ++ [nextTerm previous (n + 1)]

@[simp]
theorem prefix_length : ∀ n, (sequencePrefix n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [sequencePrefix, prefix_length n]

@[simp]
theorem zero_mem_prefix : ∀ n, 0 ∈ sequencePrefix n
  | 0 => by simp [sequencePrefix]
  | n + 1 => by simp [sequencePrefix, zero_mem_prefix n]

def a (n : ℕ) : ℕ :=
  (sequencePrefix n).getLastD 0

theorem subtraction_condition_iff (n : ℕ) :
    (n + 1 ≤ a n ∧ a n - (n + 1) ∉ sequencePrefix n) ↔
      (n + 1 < a n ∧ a n - (n + 1) ∉ sequencePrefix n) := by
  constructor
  · rintro ⟨hle, hunseen⟩
    refine ⟨?_, hunseen⟩
    by_contra hlt
    have hzero : a n - (n + 1) = 0 := by omega
    apply hunseen
    rw [hzero]
    exact zero_mem_prefix n
  · rintro ⟨hlt, hunseen⟩
    exact ⟨by omega, hunseen⟩

@[simp]
theorem prefix_succ (n : ℕ) :
    sequencePrefix (n + 1) =
      sequencePrefix n ++ [nextTerm (sequencePrefix n) (n + 1)] := by
  rfl

@[simp]
theorem a_succ (n : ℕ) :
    a (n + 1) =
      if n + 1 < a n ∧ a n - (n + 1) ∉ sequencePrefix n then
        a n - (n + 1)
      else
        a n + (n + 1) := by
  simp [a, sequencePrefix, nextTerm]

theorem a_succ_oeis (n : ℕ) :
    a (n + 1) =
      if n + 1 ≤ a n ∧ a n - (n + 1) ∉ sequencePrefix n then
        a n - (n + 1)
      else
        a n + (n + 1) := by
  simpa only [subtraction_condition_iff] using a_succ n

theorem a_mem_prefix (n : ℕ) : a n ∈ sequencePrefix n := by
  cases n with
  | zero => simp [a, sequencePrefix]
  | succ n => simp [a, sequencePrefix, nextTerm]

theorem a_0 : a 0 = 0 := by decide

theorem a_1 : a 1 = 1 := by decide

theorem a_2 : a 2 = 3 := by decide

theorem a_3 : a 3 = 6 := by decide

theorem a_4 : a 4 = 2 := by decide

theorem a_5 : a 5 = 7 := by decide

theorem a_6 : a 6 = 13 := by decide

theorem a_20 : a 20 = 42 := by
  set_option maxRecDepth 100000 in
    decide

theorem a_24 : a 24 = 42 := by
  set_option maxRecDepth 100000 in
    decide

theorem not_injective : ¬ Function.Injective a := by
  intro h
  have : (20 : ℕ) = 24 := h (a_20.trans a_24.symm)
  omega

theorem conjecture : Function.Surjective a := by
  sorry

end OeisA5132
