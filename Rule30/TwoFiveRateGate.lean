import Rule30.TwoReachLatchInput

/-!
Both arms use one unchanged controller tape. The first live DECY test
is site −1 at tick 9. Inverting just that cell keeps the whole next
tape and switches the rate packet at tick 39.
-/
namespace Rule30.Two.Feedback.Five.Rate
open Control Packet Plan.Packed Recurrent Routing Routing.Op Stride

def supply (b : Bool) : State := if b then 4 else 0

def strike (r : Row) (e : Bool) :=
  if e then toggle (run r 9) (-1) else run r 9

def onward (v : Row) : Row := fun i => run v 30 (i-18)

private def initial (b : Bool) := join 1 19 (code b) (packet 2)
private def head (b : Bool) := evolve (initial b) 9
private def after (b e : Bool) := if e then head b ^^^ (1 <<< 9) else head b
private def result (b e : Bool) := evolve (after b e) 4
private def proofSteps (c : Bool) : Dense.Steps :=
  if c then [(8,"13333"),(8,"13333")] else [(8,"13333"),(10,"31333")]

private theorem test (b : Bool) :
    checkSteps (head b) 14 27 (initial b) (Stride.parse "333")=true ∧
    (head b).testBit 9=(!b) := by decide +revert +kernel

private theorem close (b e : Bool) :
    checkSteps (result b e) 8 14 (after b e) (Stride.parse "13")=true ∧
    Five.check (supply (b ^^ e)) [140453,140453] (proofSteps (b ^^ e)) 8 (result b e)=true := by
  decide +revert +kernel

theorem ordinary (r : Row) : onward (strike r false)=frame r 3 := by
  funext i
  rw [onward,strike,if_neg (by decide),← run_add]
  rfl

theorem isolated (r : Row) (i : Int) : strike r true i≠strike r false i ↔ i= -1 :=
  toggle_one _ _ _

theorem decideY {r y : Row} {b : Bool} (a : (Device.ask b).Live r y 2) (e : Bool) :
    run r 9 (-1)=(!b) ∧ Held (onward (strike r e)) y (supply (b ^^ e)) := by
  have s := Five.safe b
  rw [commands,List.all_cons,Bool.and_eq_true] at s
  have u : LeftEq r ((Dense.cmd (code b)).load (Dense.load [140453,140453] y)) := a.base
  obtain ⟨f,g⟩ := readied (Dense.shielded s.1) u
  have p : Has r (-19) 19 (code b) := f
  have i : Has (run r 9) (-10) 14 (head b) := sound (p.append a.data) (test b).1
  refine ⟨(i 9 (by decide)).symm.trans (test b).2,?_⟩
  have q : Has (strike r e) (-10) 14 (after b e) := by
    cases e with
    | false => exact i
    | true => exact changed i 9
  let v : Row := fun j => run (strike r e) 4 (j-6)
  have z : Has v 0 8 (result b e) := by
    have l := sound q (close b e).1
    intro j hj
    rw [l j hj,show elapsed (Stride.parse "13")=4 by decide]
    unfold v
    congr 1
    omega
  have t : LeftEq v (Dense.load [140453,140453] y) := by
    intro j hj
    have m := g j hj
    change run r 13 (j+13-19)=_ at m
    rw [← m,show 13=9+4 by decide,run_add,show j+13-19=j-6 by omega]
    apply light_cone
    intro k _ hi
    cases e
    · rfl
    exact if_neg (show k≠ -1 by omega)
  have h : onward (strike r e)=frame v 2 := by
    funext j
    unfold v frame onward
    rw [translate,← run_add]
    congr 1
    omega
  rw [h]
  exact run_all (qs:=[140453,140453]) (ps:=proofSteps (b ^^ e))
    s.2 t z (close b e).2

end Rule30.Two.Feedback.Five.Rate
