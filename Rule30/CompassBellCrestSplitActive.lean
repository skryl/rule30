import Rule30.CompassBellCrestSplitVerdict

/-!
Every command inspected has a literal tape head, including
the comparison at phase 15. Negative inputs visit arbitrarily
large queues carrying the successive Thue–Morse words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)

theorem aligned (h : Nat) (u v : Word) : date h u v%36=15 := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    rw [date,tapeLength]
    have := ih (half false u) (grow v)
    omega

theorem staysEmpty (u : Word) (i j : Nat) (e : (state u i).tape=[]) (l : i≤j) :
    (state u j).tape=[] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,advance,CTS.next,ih];exact ih

namespace Input
variable (a : Input)

theorem grows (p : ¬a.hit) (k : Nat) :
    ∃ t≥k,∃ v,Trip a.seed t (body v) ∧ v.length=2^(a.h+1+k) := by
  induction k with
  | zero =>
    have g := a.arrived
    rw [if_neg p] at g
    exact ⟨_,Nat.zero_le _,_,g.join (trip (finalStep _)),
      by rw [growth,expanded,Nat.add_zero,Nat.pow_succ'];simp⟩
  | succ k ih =>
    obtain ⟨t,l,v,r,g⟩ := ih
    have z := Nat.two_pow_pos (a.h+1+k)
    exact ⟨_,by rw [bodySize];omega,_,r.join (trip (growing v)),
      by rw [growth,g,←Nat.add_assoc,Nat.pow_succ']⟩

theorem active {j : Nat} (e : Before a.seed j) : (a.atStep j).tape≠[] := by
  intro f
  by_cases p : a.hit
  · have z := a.first p
    have l : j≤a.checkAt := Nat.le_of_not_gt (fun u => e _ u z.2)
    have w := z.2.2
    rw [staysEmpty a.seed j _ f l] at w
    contradiction
  obtain ⟨t,l,v,r,g⟩ := a.grows p j
  have w := staysEmpty a.seed j _ f l
  rw [r.1] at w
  have b := congrArg List.length (show body v=[] from w)
  rw [bodySize,g,List.length_nil] at b
  have := Nat.two_pow_pos (a.h+1+j)
  omega

theorem phaseAt {j : Nat} (e : Before a.seed j) : (a.atStep j).phase.val=j%36 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g : Before a.seed j := fun i l => e i (by omega)
    have z := a.active g
    rw [atStep,advance,CTS.next]
    split
    · next h => exact False.elim (z h)
    change ((a.atStep j).phase.val+1)%36=_
    rw [ih g]
    omega

theorem candidate :
    (a.atStep a.checkAt).phase=target.mark ∧
      (a.atStep a.checkAt).tape.head?=some (decide a.hit) := by
  have b : Before a.seed a.checkAt := a.live
  have q : (a.atStep a.checkAt).phase=target.mark :=
    Fin.ext ((a.phaseAt b).trans (aligned _ _ _))
  refine ⟨q,?_⟩
  by_cases p : a.hit
  · rw [decide_eq_true p];exact (a.first p).2.2
  have g := a.active b
  have z : (a.atStep a.checkAt).tape.head?≠some true := fun f => a.quiet p _ ⟨q,f⟩
  rw [decide_eq_false p]
  generalize (a.atStep a.checkAt).tape=u at *
  rcases u with _|⟨(_|_),_⟩ <;> simp_all

end Input
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
