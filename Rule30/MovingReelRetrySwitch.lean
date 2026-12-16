import Rule30.MovingReelRetryVeto

/-! The result of the first source gate is itself causal. Reversing
only site 13 when the answer is produced switches the outcome of
all later detector tests. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan
open ForwardLoom.Braid (view view_run)

variable {x : Row} {s : Register}

theorem Born.reverseStart (g : Born x s) :
    Sender (run (toggle (run x 14) 13) 10) (initial (!s.answer)) := by
  have a := Producing.invert g
  dsimp only at a
  rw [show view x 21=Twin.after x 0 21 by rfl,Twin.combine,(Mint.initial s).2] at a
  have e : flipLow (Twin.after x (0+14) (21+ -8))=view (toggle (run x 14) 13) 13 := by
    funext j
    change (if j=0 then !run x 14 (13+j) else run x 14 (13+j))=toggle (run x 14) 13 (13+j)
    simp only [toggle,show (13:Int)+j=13 ↔ j=0 by omega]
  have f : Twin.after (view (toggle (run x 14) 13) 13) 10 (-5)=
      view (run (toggle (run x 14) 13) 10) 8 := by
    funext j
    rw [Twin.after,view_run,view,view,view,show (13:Int)+(-5+j)=8+j by omega]
  rw [e,f] at a
  rw [Sender,Dispatch,first]
  exact ⟨a.1,a.2.1⟩

theorem Born.opposite (g : Born x s) (t : Nat) :
    let y := toggle (run x 14) 13
    (lamp.fires (run y t) ↔ run x 14 13=true ∧ event (14+t)) ∧
    (watch y t ↔ run x 14 13=true ∧ event (14+t)) := by
  let y := toggle (run x 14) 13
  have q : Operating y 27 (initial (!s.answer)) := by
    have a := g.reverseStart.consume
    rw [←run_add] at a
    exact a
  have u : accepted 27 (initial (!s.answer)) t ↔ s.answer=true ∧ event (14+t) := by
    have a : accepted 27 (initial (!s.answer)) t ↔ accepted 41 (initial (!s.answer)) (14+t) := by
      apply exists_congr
      intro k
      rw [show t=moment 27 k ↔ 14+t=moment 41 k by unfold moment;omega]
    rw [a,accepted.initial]
    simp
  rw [g.contact]
  exact ⟨(q.detect (by decide) t).1.trans u,(q.detect (by decide) t).2.trans u⟩

theorem seed.pair (e : Row) :
    let x := seed (save false) e
    let y := seed (save true) e
    (∀j,j≠21 → x j=y j) ∧
    (∀t,lamp.fires (run x t) ↔ event t) ∧ (∀t,¬lamp.fires (run y t)) := by
  dsimp only
  constructor
  · intro j h
    simp only [seed,assign,if_neg h]
    rfl
  have a := seed.starts (save false) e
  have b := seed.starts (save true) e
  constructor
  · intro t
    rw [(a.signal t).1,a.contact]
    simp [show (save false).answer=false by decide]
  intro t
  rw [(b.signal t).1,b.contact]
  simp [show (save true).answer=true by decide]

end Retry
end Rule30.MovingReel
