import Rule30.CopperGuardHarborBayMenu

/-! Propagate a finite set of changing eastern prefixes.
Every omitted site is allowed to take either value each tick. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

open Center (driven)
open Center.Masks (word_next)

theorem trunc (x : Row) (l : n≤k) : word x 1 k%2^n=word x 1 n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases m : i<n
  · rw [word_bit _ _ (by omega),word_bit _ _ m,decide_eq_true m,Bool.true_and]
  rw [decide_eq_false m,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

def width (t : Nat) := 34-(t-19)/3
def extend (t v : Nat) (b : Bool) :=
  driven (v+2^(width t)*b.toNat) (decide (t%10≠9))%2^(width (t+1))

def evolve (t v : Nat) := [extend t v false,extend t v true]

theorem stepWide (h : Boot x) (t : Nat) :
    word (run x (t+1)) 1 (width (t+1)) ∈ evolve t (word (run x t) 1 (width t)) := by
  have l : width (t+1)≤width t := by unfold width;omega
  let y := run x t
  have e : word (step y) 1 (width t)=
      driven (word y 1 (width t+1)) (y 0)%2^(width t) := word_next y 0 (width t)
  have c : y 0=decide (t%10≠9) := h.center t
  rw [join y 1 (width t) 1,c,show word y (1+↑(width t)) 1=
    (y (1+↑(width t))).toNat by simp [word]] at e
  change word (step y) 1 (width (t+1)) ∈ _
  rw [←trunc (step y) l,e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ l)]
  cases u : y (1+↑(width t))
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem keep (w : Nat) (s v : List Nat) (h : w∈s ∨ w∈v) :
    w∈List.eraseDups.loop s v := by
  induction s generalizing v with
  | nil => simpa [List.eraseDups.loop] using h
  | cons x s ih =>
    rw [List.eraseDups.loop]
    rw [List.mem_cons] at h
    split
    · rename_i m
      apply ih
      rcases h with (rfl|g)|g
      · exact .inr (List.mem_of_elem_eq_true m)
      · exact .inl g
      exact .inr g
    apply ih
    rcases h with (rfl|g)|g
    · exact .inr List.mem_cons_self
    · exact .inl g
    exact .inr (List.mem_cons_of_mem _ g)

def choices (s : List Nat) : Nat → List Nat
  | 0 => s
  | t+1 => ((choices s t).flatMap (evolve t)).eraseDups

theorem covered (h : Boot x) {s : List Nat} (m : word x 1 34 ∈ s) (t : Nat) :
    word (run x t) 1 (width t) ∈ choices s t := by
  induction t with
  | zero => exact m
  | succ t ih =>
    rw [choices]
    apply keep _ _ [] (.inl _)
    exact List.mem_flatMap.mpr ⟨_,ih,stepWide h t⟩

theorem allWords (h : Boot x) {s : List Nat} (m : word x 1 34 ∈ s)
    (l : n≤width t) (p : (choices s t).all (fun r => r%2^n==v)=true) :
    word (run x t) 1 n=v := by
  rw [←trunc (run x t) l]
  exact beq_iff_eq.mp ((List.all_eq_true.mp p) _ (covered h m t))

end Bay

end Rule30.Copper.GuardHarbor
