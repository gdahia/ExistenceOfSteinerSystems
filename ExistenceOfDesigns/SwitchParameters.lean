/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.GCD.Basic

/-!
# The field size for finite switches

The least prime factor of $q!+1$ is an explicit prime larger than $q$.
The splitting switch has $qp$ vertices and $p^2$ cliques in each decomposition.
-/

@[expose] public section

namespace SimpleGraph.SplittingSwitch

/-- The prime used for the finite field in the splitting switch. -/
def p (q : ℕ) : ℕ := (q.factorial + 1).minFac

lemma prime_p (q : ℕ) : (p q).Prime := by
  exact Nat.minFac_prime (ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos q)))

lemma lt_p (q : ℕ) : q < p q := by
  apply (Nat.coprime_factorial_iff
    (ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos q)))).mp
  simp

lemma p_le_factorial_add_one (q : ℕ) : p q ≤ q.factorial + 1 := by
  exact Nat.minFac_le (Nat.succ_pos _)

end SimpleGraph.SplittingSwitch
