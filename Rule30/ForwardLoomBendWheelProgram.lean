import Rule30.ForwardLoomBendWheelTerminal

/-! Any finite list of Wheel maps, followed by one final release.
The finite and infinite machines have the same physical admission pin. -/
namespace Rule30.ForwardLoom.Bend.Wheel.Stop
open HiddenTile
open HiddenTile.Willow (Slot encode older newer pair)
open HiddenTile.Twig (Feed state)
open HiddenTile.Ivy (machine)
open HiddenTile.Cascade (set)
open Two.Feedback.Five (Held)

def load (f : Feed) (n : Nat) : Nat → Row
  | 0 => terminal
  | m+1 => tape (f n) (load f (n+1) m)

def Script (x : Row) (f : Feed) (n m : Nat) (i : Slot) :=
  Held (machine x) (load f n m) (encode i)

variable {x : Row} {f : Feed} {n m : Nat} {i : Slot}

theorem Script.turn (g : Script x f n (m+1) i) :
    Turn (machine x) i (f n) (load f (n+1) m) := g

theorem Script.finish (g : Script x f n 0 i) : Terminal x i := g

theorem Script.next (g : Script x f n (m+1) i) :
    Script (run x period) f (n+1) m (f n i) := by
  rw [Script,machine_run]
  exact g.turn.finish

theorem Script.after (g : Script x f n m i) (k : Nat) (l : k≤m) :
    Script (atTurn x k) f (n+k) (m-k) (state f n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    have h := ih (by omega)
    rw [show m-k=m-(k+1)+1 by omega] at h
    rw [atTurn,Nat.mul_succ,run_add,state]
    exact h.next

theorem Script.during (g : Script x f n m i) (k : Nat) (l : k<m) :
    Turn (machine (atTurn x k)) (state f n i k) (f (n+k))
      (load f (n+k+1) (m-(k+1))) := by
  have h := g.after k (by omega)
  rw [show m-k=m-(k+1)+1 by omega] at h
  exact h.turn

theorem Script.endAt (g : Script x f n m i) :
    Terminal (atTurn x m) (state f n i m) := by
  have h := g.after m (by omega)
  rw [Nat.sub_self] at h
  exact h.finish

theorem Script.stored (g : Script x f n m i) (k : Nat) (l : k≤m) :
    head x k=older (state f n i k) ∧ waiting x k=newer (state f n i k) :=
  Willow.cells (g.after k l)

theorem Script.raw (g : Script x f n m i) (k : Nat) (l : k≤m) :
    run (atTurn x k) 15977 1640=head x k ∧ child x k=head x k := by
  have a : Twig.Raw (Ivy.aperture (atTurn x k) 0) (older (state f n i k)) := by
    rcases Nat.lt_or_eq_of_le l with s|rfl
    · exact Twig.raw (g.during k s).home.start.window
    exact Twig.raw g.endAt.start.window
  rw [(g.stored k l).1,child]
  exact ⟨(Ivy.position _ 0).1.symm.trans a.2.2.1,
    (Ivy.position _ 0).2.symm.trans a.2.2.2.1⟩

theorem Script.admit (g : Script x f n m i) (k : Nat) (l : k<m) :
    Admission (machine (arrive x k)) (state f n i (k+1)) (load f (n+k+1) (m-(k+1))) := by
  rw [arrive,run_add,machine_run,state]
  exact (g.during k l).admit

theorem Script.received (g : Script x f n m i) (k : Nat) (l : k<m) :
    arrive x k 16863=older (state f n i (k+1)) ∧ fresh x k=newer (state f n i (k+1)) := by
  rw [fresh,(g.admit k l).center.2,Bool.not_not]
  exact ⟨(g.admit k l).center.1,rfl⟩

theorem Script.changed (g : Script x f n m i) (k : Nat) (l : k<m) (v : Bool) :
    Script (run (write x k v) 11) f (n+k+1) (m-(k+1))
      (pair (older (state f n i (k+1))) v) := by
  have e : machine (write x k v)=set (machine (arrive x k)) 12 (!v) := by
    funext j
    rw [machine,write,Fir.view,Cascade.set,Cascade.set,machine,Fir.view]
    simp only [show (16856:Int)+j=16868 ↔ j=12 by omega]
  rw [Script,machine_run,e]
  exact (g.admit k l).1.changed v

end Rule30.ForwardLoom.Bend.Wheel.Stop
