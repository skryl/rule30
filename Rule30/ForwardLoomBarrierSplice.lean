import Rule30.ForwardLoomBarrierSite

/-! Diagnostics allowing either a single exterior edit or
repeated restoration of an entire exterior. -/
namespace Rule30.ForwardLoom.Barrier
open Scale (detector pin)
open Weave (Script)

def splice (x y : Row) (u t : Nat) : Row :=
  if t<u then run x t else run y (t-u)

def restore (B : Int) (x y : Row) : Nat → Row
  | 0 => y
  | t+1 => fun i => if i<B then step (restore B x y t) i else run x (t+1) i

theorem restored (B : Int) (x y : Row) :
    Safe (restore B x y) B ∧ ∀t i,B≤i → restore B x y (t+1) i=run x (t+1) i := by
  constructor
  · intro t i h
    simp only [restore,if_pos h]
  intro t i h
  simp only [restore,if_neg (by omega : ¬i<B)]

variable {x y : Row} {u : Nat} {B : Int} {w : Script} {k : Nat}

theorem spliced (a : ∀i,i<B → y i=run x u i) :
    Safe (splice x y u) B := by
  intro t i hi
  rcases Nat.lt_trichotomy (t+1) u with h|h|h
  · rw [splice,if_pos h,splice,if_pos (by omega)];rfl
  · rw [splice,if_neg (by omega),splice,if_pos (by omega),Nat.sub_eq_zero_of_le (by omega),
      run,a i hi,←h,run]
  rw [splice,if_neg (by omega),splice,if_neg (by omega),show t+1-u=t-u+1 by omega,run]

theorem continuation (q : Balance.Setup x w k) (g : pin w+591≤B)
    (l : 0<u) (a : ∀i,i<B → y i=run x u i)
    (z : ∀t,t<u → ¬detector.fires (run x t)) :
    detector.eventually y ↔ detector.eventually x := by
  have e : splice x y u 0=x := by rw [splice,if_pos l,run]
  have p := (spliced a).outcome (show Balance.Setup (splice x y u 0) w k by rw [e];exact q)
    (show splice x y u 0 (pin w)=x (pin w) by rw [e]) g
  rw [q.outcome rfl,←p]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨u+t,by rw [splice,if_neg (by omega),Nat.add_sub_cancel_left];exact h⟩
  rintro ⟨t,h⟩
  rw [splice] at h
  split at h
  · exact False.elim (z _ ‹_› h)
  exact ⟨_,h⟩

theorem repeated (q : Balance.Setup y w k) (g : pin w+591≤B) :
    (∃ t,detector.fires (restore B x y t)) ↔ detector.eventually y := by
  rw [(restored B x y).1.outcome (w:=w) (k:=k) q rfl g,q.outcome rfl]
  rfl

end Rule30.ForwardLoom.Barrier
