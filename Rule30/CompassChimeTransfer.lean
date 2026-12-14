import Rule30.CompassChimeWrite

/-!
The first result reappears at the opposite receiver. On a long
command that receiver completes its write before the return. The
original bit of the first word is retained.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Gray (index state)
open Turn (branch)
open Ruler (frame)

variable (q : Panel)

theorem writeSecond {n j : Nat} (h : j=index n) (b : branch n j=true) :
    let x := q.row n
    let t := q.P*middle j
    let z := frame x t
    let y := q.load z (j+1)
    let v := q.result x j ^^ q.bias j
    q.P*fast j≤t ∧ t+q.actionTime (j+1)<q.ticks n ∧
      y (q.receiver j)=v ∧ y (q.selector (j+1))=v ∧
      q.result z (j+1)=(y (q.receiver (j+1)) ^^ v) ∧
      (q.result z (j+1) ^^ q.bias (j+1))=(state (Turn.step n)).record (j+1) ∧
      (state (Turn.step n)).record j=(state n).record j := by
  let m := n+2^j
  have s := (Turn.promoted h b).1
  have z : frame (q.row n) (q.P*middle j)=q.row m := by
    rw [row,row,q.offset,←twice h]
  have u := q.forward h
  have p := q.sync s
  have w := q.decreasing (show j+1<j+1+3 by omega)
  have y : q.tag (j+1)<q.selector (j+1) :=
    Int.lt_trans (q.decreasing (show j+1+1<j+1+3 by omega)) (q.range _).1
  have v := (q.holds s).1
  have k := (Turn.Panel.long q h b).2.2.2.2.2
  have e : q.ticks n=q.P*slow j := by rw [ticks,duration,←h,b];rfl
  have t : q.P*middle j+q.actionTime (j+1)<q.P*slow j := by
    have f := (q.timely (j+1)).2
    have g := Nat.mul_lt_mul_of_pos_left (show middle j+6*2^(j+1)<slow j by
        have := (order j).2.2
        unfold fast at *
        have := Nat.two_pow_pos (j+1)
        omega) (q.e.positive q.i)
    change q.P*(middle j+6*2^(j+1))<q.P*slow j at g
    rw [Nat.mul_add] at g
    omega
  dsimp only at u ⊢
  rw [z,(q.holds h).2.2,(q.holds s).2.2,v,e]
  exact ⟨Nat.mul_le_mul_left _ (order j).2.1,t,
    (p _ w).trans u.1,(p _ y).trans u.2.1,u.2.2.1,k.2,k.1⟩

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
