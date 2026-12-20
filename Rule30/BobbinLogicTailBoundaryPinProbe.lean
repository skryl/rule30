import Rule30.BobbinLogicTailBoundaryPinPhase

/-! A periodic sampling rule for the promise m = 3 or 4 modulo five.
The first sampled low recovers the residue. The observation moves
with the register and does not constitute a stationary halt detector. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four.Pin
open RingScan (steps steps_add atTime run_eq)
set_option Elab.async false
set_option maxHeartbeats 2000000

def samplePhase (j : Nat) := j%5=0 ∨ j%5=4

theorem finalPhase (k m : Nat) (r : m%5≠0) :
    let t := instant (init (5^k*m)) k
    t%5=(1+m)%5 := by
  obtain ⟨_,f,d⟩ := firstHit k m r
  have c := position rfl f _ (Nat.le_refl _)
  rw [d] at c
  exact (congrArg Fin.val c.symm).trans (Nat.add_mod 1 m 5).symm

theorem matchFirst (k m : Nat) (r : m%5=3 ∨ m%5=4) :
    let a := init (5^k*m)
    let t := instant a k
    ∀j,j≤t → (samplePhase j ∧ armed (run (enter a) j)=true ↔ j=t) := by
  have nz : m%5≠0 := by omega
  obtain ⟨_,f,_⟩ := firstHit k m nz
  have g := finalPhase k m nz
  dsimp only at g ⊢
  intro j l
  constructor
  · rintro ⟨s,b⟩
    rcases Nat.eq_or_lt_of_le l with e|e
    · exact e
    obtain ⟨u,v⟩ := ordinaryBefore k m nz _ e b
    rcases s with h|h
    · exact (u (Fin.ext h)).elim
    · exact (v (Fin.ext h)).elim
  · rintro rfl
    refine ⟨by unfold samplePhase;omega,?_⟩
    generalize run _ _=x at f ⊢
    obtain ⟨q,_|⟨b,w⟩⟩ := x
    · contradiction
    simp only [read,flag,decide_eq_true_eq] at f
    simp [armed,f.1,f.2.1]

theorem firstSample {x : RingScan.Tape} {v : Nat → Pins} {n k m : Nat}
    (r : m%5=3 ∨ m%5=4)
    (h : Supply x n v (5^k*m) (instant (init (5^k*m)) k)) :
    let t := instant (init (5^k*m)) k
    ∀j,j≤t → (samplePhase j ∧ gate x n j=true ↔ j=t) := by
  dsimp only
  intro j l
  rw [(h.correct (firstHit k m (by omega)).2.1 j l).2.1]
  exact matchFirst k m r _ l

theorem physical (x : RingScan.Tape) (n j : Nat) :
    gate x n j=(!Rule30.run (RingScan.row x) (523*j+7) (1-n-260*(j:Int))) := by
  have h : atTime x (523*j+7) (n+783*j+6)=steps x (523*j+7) (n+783*j+6) := by rw [run_eq]
  simp only [atTime,Cascade.frame,Int.zero_add] at h
  rw [gate,←h,show (↑(523*j+7:Nat)-↑(n+783*j+6:Nat):Int)=1-n-260*(j:Int) by omega]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four.Pin
