import Rule30.BobbinLogicReturnCyclerTwinLanes

/-! Reorder the five sequential entering histories by their
additive offsets. Restoration becomes rotation of a board.
The cost accumulated in parallel equals the recovered mass. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut.Lanes
open Action (act below)
open Energy (mass)
open Normal (move)
set_option Elab.async false
set_option maxHeartbeats 800000

theorem rotateCost (d : Digit) (e : d≠0) (x : Tape) (a : Lane)
    (h : act (rolls d x 5) (row a)=row a) :
    ∃k : Board, follow k x=turn k d ∧ cost k x=mass (below (rolls d x 5) (row a)) := by
  let b := run a (move 0 x)
  let c := run b (move d x)
  let f := run c (move (d+d) x)
  let g := run f (move (d+(d+d)) x)
  let k := pack d a b c f g
  have i := unpack d e a b c f g
  change k 0=a ∧ k d=b ∧ k (d+d)=c ∧ k (d+(d+d))=f ∧ k (d+(d+(d+d)))=g at i
  obtain ⟨a0,b0,c0,f0,g0⟩ := i
  refine ⟨k,?_,?_⟩
  · rw [rollsEq] at h
    simp only [Action.append,runEq,runJoin] at h
    have last : run g (move (d+(d+(d+d))) x)=a := rowInj h
    funext j
    simp only [follow,turn]
    rcases cover d j e with rfl|rfl|rfl|rfl|rfl
    · rw [a0,(show ∀d : Digit,0+d=d by decide),b0]
    · rw [b0,c0]
    · rw [c0,(show ∀d : Digit,d+d+d=d+(d+d) by decide),f0]
    · rw [f0,(show ∀d : Digit,d+(d+d)+d=d+(d+(d+d)) by decide),g0]
    · rw [g0,last,(show ∀d : Digit,d+(d+(d+d))+d=0 by decide),a0]
  · rw [cost,subtotal _ d e,rollsEq]
    simp only [Action.below.product,runEq,mass.join,a0,b0,c0,f0,g0,Nat.add_assoc]
    rfl

theorem boardOf {p q r : Digit} {u : Tape}
    (a : Active 5 [p,q,r] u) (b : (send 0 u).write≠0) :
    ∃(k : Board) (d : Digit) (x : Tape),d≠0 ∧ 0<x.length ∧
      follow k x=turn k d ∧ cost k x=x.length := by
  let x := (send p u).ones
  let d := (send 0 u).write
  obtain ⟨t,z⟩ := probeOf a
  obtain ⟨k,h,v⟩ := rotateCost d b x (q,r) t.1
  have l : x.length=mass u := mass.length u p
  refine ⟨k,d,x,b,l.symm ▸ positive a,h,?_⟩
  rw [v,l]
  exact congrArg mass z.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut.Lanes
