import Rule30.ForwardLoomDepthEarlier

/-! The one-cell diagnostic can precede the actual launch by one
ordinary tick. No mark is inserted at the stationary detector. -/
namespace Rule30.ForwardLoom.Balance
open Scale (detector pin)

theorem shifted (s : Station) (e : Nat) (x : Row)
    (a : step x=run (s.start e) s.ticks) :
    detector.eventually (step (changed x s.point)) ↔ detector.eventually (s.edited e) := by
  have h : Setup (step x) s.tape s.threshold := by rw [a];exact s.installed e
  have q := prepared h
  have l : step (changed x (pin s.tape)) (pin s.tape)=s.edited e (pin s.tape) := by
    rw [q.2,a,Station.edited,Weave.edit,if_pos (show pin s.tape=Scale.start s.tape+957 from rfl)]
  rw [Station.point,q.1.outcome l,(s.tested e).outcome rfl]

theorem dark {p : Int} (x : Row) (l : 1<p) (a : ¬detector.fires x) :
    ¬detector.fires (changed x p) := by
  intro z
  apply a
  apply (Scale.fires x 0).mpr
  have h := (Scale.fires (changed x p) 0).mp z
  intro i u
  have g := h i u
  simp only [Ruler.frame,run,Int.natCast_zero,Int.sub_zero,Int.add_zero] at *
  have v : 0<neighbor x p := by unfold neighbor;split <;> omega
  rw [changed,if_neg (by omega)] at g
  exact g

theorem subsequent (x : Row) (a : ¬detector.fires x) :
    detector.eventually x ↔ detector.eventually (step x) := by
  constructor
  · rintro ⟨_|t,h⟩
    · exact (a h).elim
    exact ⟨t,by rwa [show run (step x) t=run x (t+1) by rw [Nat.add_comm,run_add];rfl]⟩
  rintro ⟨t,h⟩
  exact ⟨1+t,by rw [run_add];exact h⟩

end Rule30.ForwardLoom.Balance

namespace Rule30.SparseTag.Depth
open ForwardLoom.Balance (Station changed neighbor)
open ForwardLoom.Scale (detector)

variable (m n : Nat) (b : Bool)

def priorRow := run (start m n b) (ticks (size m n)-1)
def neighborRow := changed (priorRow m n b) (site (size m n))

theorem preceding : step (priorRow m n b)=run (start m n b) (station m n).ticks := by
  have a : 0<age (middle m n) := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (earlier (middle m n) true (Nat.le_refl _))
  have e : 0<ticks (size m n) := Nat.mul_pos
    (Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.seed program).positive a
  rw [(geometry m n).1,priorRow,←run,show (ticks (size m n)-1).succ=ticks (size m n) by omega]

theorem neighborEffect : detector.eventually (neighborRow m n b) ↔ m≠n ∨ b=false := by
  have e : ¬detector.fires (priorRow m n b) := by
    apply (contact m n b).2.2.2
    rw [(geometry m n).1];omega
  have f : 1<site (size m n) := by unfold site;omega
  rw [neighborRow,ForwardLoom.Balance.subsequent _ (ForwardLoom.Balance.dark _ f e),
    ←(geometry m n).2.1,
    ForwardLoom.Balance.shifted (station m n) (entry m n b) _ (preceding m n b),←edit,
    intervention]

theorem neighborOnly (i : Int) :
    neighborRow m n b i≠priorRow m n b i ↔ i=neighbor (priorRow m n b) (site (size m n)) :=
  ForwardLoom.Balance.single ..

end Rule30.SparseTag.Depth
