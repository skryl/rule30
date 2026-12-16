import Rule30.CopperGuardBeaconRank

/-!
No external phase, rank, tape, deadline or arm condition
appears in this detector. A moving reader is still responsible
for following the nonlocal transitions between the physical
rows. At those contacts the test uses a fixed separation.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open GuardSentinel (film)

variable (p : Program) (w : Word)

inductive Reach : Nat → Prop where
  | start : Reach (GuardBeacon.start p w)
  | step {u d : Nat} : Reach u → edge p w u d → Reach (u+d)

inductive Travel (u : Nat) : Nat → Nat → Prop where
  | zero : Travel u 0 u
  | step {n v d : Nat} : Travel u n v → edge p w v d → Travel u (n+1) (v+d)

def on (u : Nat) := raised (board p w) (film p w u)
def matchAt (u v : Nat) := Reach p w u ∧ on p w u ∧ Travel p w u 12 v ∧ on p w v

def detector := ∃ u v, matchAt (table p) (line w) u v

theorem journey {u : Nat} : Reach p w u ↔ ∃ k,Visit p w k u := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨_,.start⟩
    | step _ e ih =>
      obtain ⟨k,v⟩ := ih
      exact ⟨_,.step v e⟩
  rintro ⟨k,h⟩
  induction h with
  | start => exact .start
  | step _ e ih => exact .step ih e

theorem count {k u n v : Nat} (h : Visit p w k u) :
    Travel p w u n v ↔ Visit p w (k+n) v := by
  constructor
  · intro a
    induction a with
    | zero => exact h
    | step _ e ih => exact .step ih e
  intro a
  induction n generalizing v with
  | zero =>
    rw [show v=u from (authentic p w a).2.trans (authentic p w h).2.symm]
    exact .zero
  | succ n ih =>
    rw [←Nat.add_assoc] at a
    cases a with
    | step b m => exact .step (ih b) m

theorem matchIff {u v : Nat} :
    matchAt p w u v ↔ ∃ k, Pair p w k u v := by
  constructor
  · rintro ⟨a,b,e,f⟩
    obtain ⟨k,g⟩ := (journey p w).mp a
    have t := (count p w g).mp e
    exact ⟨k,g,(raisedIff p w g).mp b,t,(raisedIff p w t).mp f⟩
  rintro ⟨k,g,b,t,f⟩
  exact ⟨(journey p w).mpr ⟨_,g⟩,(raisedIff p w g).mpr b,
    (count p w g).mpr t,(raisedIff p w t).mpr f⟩

theorem inside {u v : Nat} (a : matchAt p w u v) {n t : Nat}
    (h : 0<n) (l : n<12) (g : Travel p w u n t) : ¬on p w t := by
  obtain ⟨k,b⟩ := (matchIff p w).mp a
  have j := (count p w b.1).mp g
  exact mt (raisedIff p w j).mp (silentGap p w b (by omega) (by omega) j)

theorem exactDetector : detector p w ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←exactEvent]
  constructor
  · rintro ⟨u,v,a⟩
    obtain ⟨k,g⟩ := (matchIff _ _).mp a
    exact ⟨k,u,v,g⟩
  rintro ⟨k,u,v,a⟩
  exact ⟨u,v,(matchIff _ _).mpr ⟨k,a⟩⟩

theorem uniqueMatch {u v s t : Nat} (a : matchAt p w u v) (b : matchAt p w s t) :
    u=s ∧ v=t := by
  obtain ⟨_,h⟩ := (matchIff _ _).mp a
  obtain ⟨_,g⟩ := (matchIff _ _).mp b
  exact (lone p w h g).2

end Rule30.Copper.GuardBeacon
