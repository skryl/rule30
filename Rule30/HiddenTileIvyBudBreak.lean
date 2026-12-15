import Rule30.HiddenTileIvyBudAlarm

/-! Exact comparison and parity times, including every offset
within a period. The four inputs have three different first
reports and one permanently productive trajectory. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot)

def responds (i : Slot) (t : Nat) :=
  i=0 ∨ (i=1 ∧ 24616<t) ∨ (i=2 ∧ odd t)

variable {x : Row} {r : Nat → Row} {n : Nat} {i : Slot}

theorem cases4 (i : Slot) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert

theorem Ready.edge (g : Ready x n i) (t : Nat) :
    run x (t+length n) 0≠run x t 0 ↔ differs (next i) i t := by
  have h := g.compare g (t/length n+1) (t/length n) (Nat.mod_lt t (length.pos n))
  rw [Nat.mul_succ,show length n*(t/length n)+length n+t%length n=t+length n by
    have := Nat.div_add_mod t (length n);omega,Nat.div_add_mod,
    show state i (t/length n+1)=next i from if_neg (Nat.succ_ne_zero _),state] at h
  rw [h]
  by_cases z : t<length n
  · rw [if_pos (Nat.div_eq_of_lt z),Nat.mod_eq_of_lt z]
  rw [if_neg (show ¬t/length n=0 by
      have := Nat.div_add_mod t (length n)
      have := Nat.mod_lt t (length.pos n)
      intro q
      have e := Nat.div_add_mod t (length n)
      rw [q,Nat.mul_zero] at e
      omega)]
  exact iff_of_false (by simp [differs]) (by unfold differs length at *;omega)

theorem parity.lone {f h : Nat → Bool} {u : Nat} (q : ∀t,t<u → (f t≠h t ↔ t=24616)) :
    parity f u≠parity h u ↔ 24616<u := by
  induction u with
  | zero => exact iff_of_false (by simp [parity]) (by omega)
  | succ u ih =>
    have e : ∀a b c d : Bool,((a ^^ b)≠(c ^^ d)) ↔
        (a≠c ∧ ¬b≠d) ∨ (¬a≠c ∧ b≠d) := by decide
    rw [parity,parity,e,ih (fun t h => q _ (by omega)),q _ (by omega)]
    omega

theorem Ready.firstParity (g : Ready x n i) :
    matchParity (run x) n 0 ↔ i=0 := by
  rcases cases4 i with rfl|rfl|rfl|rfl
  · refine iff_of_true (alarm.parity ?_) rfl
    intro u _
    rw [Nat.zero_add]
    exact Ready.reference g u
  · have e : ¬matchParity (run x) n 0 := by
      apply (parity.lone (u:=length n) _).mpr
      · unfold length;omega
      intro u l
      have h := g.compare (seed.ready n 0) 0 0 l
      rw [Nat.mul_zero] at h
      rw [h]
      change differs 1 0 u ↔ _
      simp [differs,sensitive,show Willow.older 1=false by rfl,show Willow.older 0=false by rfl]
    exact iff_of_false e (by decide)
  · have e := (seed.ready n 3)
    have q : count (run x) n 0=count (run (seed n 3)) n 0 := by
      apply parity.equal
      intro j l
      have a := g.compare e 0 0 l
      rw [Nat.mul_zero] at a
      exact Decidable.byContradiction (fun u => Count.Peak.hidden _ ((a.mp u).imp
        (fun ⟨h,p⟩ => ⟨h,Ne.symm p⟩) (fun ⟨h,p⟩ => ⟨h,Ne.symm p⟩)))
    rw [matchParity,q]
    exact iff_of_false (Ready.ones e 0) (by decide)
  exact iff_of_false (Ready.ones g 0) (by decide)

theorem matchParity.slide (r : Nat → Row) (n t : Nat) :
    matchParity r n (t+1) ↔
      (matchParity r n t ↔ ¬(r (t+length n) 0≠r t 0)) := by
  rw [matchParity,count.slide,matchParity]
  exact (by decide : ∀a b c d : Bool,((a ^^ b) ^^ c)=d ↔ (a=d ↔ ¬c≠b)) _ _ _ _

theorem responds.step (i : Slot) (t : Nat) :
    responds i (t+1) ↔ (responds i t ↔ ¬differs (next i) i t) := by
  rcases cases4 i with rfl|rfl|rfl|rfl <;>
    simp [responds,odd,differs,show next 0=0 by rfl,show next 1=0 by rfl,
      show next 2=0 by rfl,show next 3=3 by rfl,show Willow.older 0=false by rfl,
      show Willow.older 1=false by rfl,show Willow.older 2=true by rfl] <;> omega

theorem Ready.parityAt (g : Ready x n i) (t : Nat) :
    matchParity (run x) n t ↔ responds i t := by
  induction t with
  | zero => rw [g.firstParity];simp [responds,odd]
  | succ t ih => rw [matchParity.slide,g.edge,ih,responds.step]

end Rule30.HiddenTile.Ivy.Bud
