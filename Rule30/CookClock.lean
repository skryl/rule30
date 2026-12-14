import Rule30.CookClockPair
import Rule30.CookCutoff

/-!
A pilot with a marked instruction and one without it can agree
on the complete moving future after a positive shift divisible
by any given clock period. This applies to both installed layouts.
-/

namespace Rule30.Cook.Clock
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)

def aliasAt (encode : Word → Row) (m : Nat) : Prop :=
  ∃ u v k, ¬reports u ∧ reports v ∧ u.length=v.length ∧ v.length≤3*m ∧
    0<k ∧ frame (encode u) (m*k)=encode v

abbrev leftCode := (Queue.code Plan.pilot.prog).row

theorem queue (m : Nat) (h : 0<m) : aliasAt leftCode m := by
  obtain ⟨u,v,k,no,yes,e,z,p,b⟩ := binary.pair m h
  let q := Queue.panel Plan.pilot.prog
  have t := Queue.timely (Queue.data Plan.pilot.prog)
  have r : 0<q.P := Nat.lt_of_le_of_lt (Nat.zero_le _) t
  refine ⟨u,v,q.P*k,no,yes,e,z,Nat.mul_pos r p,?_⟩
  have a := Queue.nested Plan.pilot.prog u v (by omega)
  rw [b,Nat.add_sub_cancel_left,Nat.mul_left_comm] at a
  exact a

theorem ring (m : Nat) (h : 0<m) : aliasAt Ring.code.row m := by
  obtain ⟨u,v,k,no,yes,e,z,p,b⟩ := hex.pair m h
  refine ⟨u,v,32*k,no,yes,e,z,by omega,?_⟩
  rw [Ring.encoded,Ring.encoded,Ring.row,Ring.row,HeadPilot.live,HeadPilot.live,
    ←Ruler.add,Nat.mul_left_comm m 32]
  simp only [Ring.launch,Ring.scale,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
  rw [b]
  refine congrArg (frame HeadPilot.seed) ?_
  omega

variable {encode : Word → Row} {m : Nat}

/-- The local test can use the entire moving row and all of its
future. Delaying the start by a multiple of the period must preserve
a hit on that same row. -/
theorem aliasAt.excludes (a : aliasAt encode m) (A : Nat → Row → Prop)
    (later : ∀ t x k, A t x → A (m*k+t) x) :
    ¬∀ w, reports w ↔ ∃ t, A t (frame (encode w) t) := by
  intro h
  obtain ⟨u,v,k,no,yes,_,_,_,f⟩ := a
  obtain ⟨t,p⟩ := (h v).mp yes
  apply no
  apply (h u).mpr
  exact ⟨m*k+t,by rw [Ruler.add,f];exact later t _ k p⟩

theorem aliasAt.modulo (a : aliasAt encode m) (A : Nat → Row → Prop) :
    ¬∀ w, reports w ↔ ∃ t, A (t%m) (frame (encode w) t) := by
  apply a.excludes (fun t => A (t%m))
  intro t x k h
  simpa only [Nat.mul_add_mod] using h

/-- In absolute coordinates this includes masks on tick and site
residues, as well as an expanding cone. A detector confined to one
absolute site does not satisfy the translation premise. -/
theorem aliasAt.mask (a : aliasAt encode m) (D : Nat → Int → Prop)
    (closed : ∀ t i, D t i → D (m+t) (i+m)) (w : Marker) :
    ¬∀ v, reports v ↔ ∃ t i, D t i ∧ w.present (encode v) t i := by
  intro h
  apply a.excludes _ (Cutoff.admissible closed w).delay
  intro v
  exact (h v).trans (Cutoff.searches _ _ _).symm

end Rule30.Cook.Clock
