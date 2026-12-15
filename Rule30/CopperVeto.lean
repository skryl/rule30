import Rule30.CopperSync

/-! At the common wait the flag and the ordinary outcome disagree
in one raw decision cell. The moving 01 and a stationary column
within this flight both carry the decision. On the flag run a
single diagnostic flip also travels to the west at full speed. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel limit)
open Siren (flag encode)

variable (q : Panel) (j : Nat) (u : Word) (m : Nat)

theorem spacing (a n : Nat) : q.distance a+n≤q.distance (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := q.decreasing (show a+n<a+(n+1) by omega)
    have f := (q.geometry (a+n)).2.1
    have g := (q.geometry (a+(n+1))).2.1
    omega

theorem width (w : Word) :
    m+8≤depth q (limit j u+edge w) (ceiling j u m) := by
  have z : edge w≤4 := by
    cases w with
    | nil => decide
    | cons b w => cases b <;> simp [edge]
  have h := spacing q (limit j u+edge w) (12+m-edge w)
  rw [show limit j u+edge w+(12+m-edge w)=ceiling j u m by unfold ceiling;omega] at h
  unfold depth
  omega

def outcome (w : Word) (b : Bool) := trial q j u m (if b then flag else encode w)

theorem decision (w : Word) (b : Bool) :
    let x := outcome q j u m w b
    let k := limit j u+edge w
    q.clear k x=true ∧ x (q.tap k)=(!b) ∧
    run x (lag q k) (site q k)=b ∧
    (pair x q.source (q.distance k/2) ↔ b=true) := by
  have a := gap j u m w
  cases b with
  | false =>
    simp only [outcome,Bool.false_eq_true,if_false]
    have h := ordinary q j u m w
    refine ⟨h.1,h.2,?_,?_⟩
    · rw [passage q _ _ h.1,h.2];rfl
    rw [pulse _ _ _ _ h (.inr rfl)]
    simp
  | true =>
    simp only [outcome,if_true]
    have h := lit q j u m
    obtain ⟨_,c,f,_⟩ := reach _ _ _ _ h a
    refine ⟨c,f,?_,?_⟩
    · rw [passage q _ _ c,f];rfl
    rw [pulse _ _ _ _ h (.inl a)]
    exact iff_of_true (by omega) trivial

theorem veto (w : Word) (i : Nat) (s : 2*i<m+8) :
    let x := trial q j u m flag
    let r := q.tap (limit j u+edge w)
    west x r i=false ∧ west (flip x r) r i=true := by
  have a := gap j u m w
  have d := width q j u m w
  have h := lit q j u m
  have z := transmit q _ _ h a 0 i (by omega) (by omega)
  have p := (reach _ _ _ _ h a).2.2.1
  simp [run,decide_eq_false (show 2*i≠depth q (limit j u+edge w) (ceiling j u m)
    by omega),p] at z
  exact ⟨z.1,by rw [z.2,z.1];rfl⟩

end Rule30.Copper
