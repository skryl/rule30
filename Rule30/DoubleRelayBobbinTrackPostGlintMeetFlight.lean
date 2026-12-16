import Rule30.DoubleRelayBobbinTrackPostGlintMeetBoard

/-! The operands start as two individual cells and fly in opposite
directions at unit speed. Their first collision creates the XOR.
One ordinary tick later their AND appears at the center. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
open Rule30.Double
set_option Elab.async false

theorem pulse_head (a : Bool) (t : Nat) : (pulse a t).testBit 0=a := by
  induction t with
  | zero => cases a <;> decide
  | succ t ih =>
    rw [pulse]
    simp [-Nat.testBit_zero,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_or,ih]

private theorem seed_bit (a b : Bool) (i T : Nat) :
    (east T a b).testBit i=
      ((decide (i=1) || (decide (i=2) && b)) ^^ (decide (i=2*T) && a)) := by
  rw [east,Nat.testBit_xor]
  have first : (car b 0).testBit i=(decide (i=1) || (decide (i=2) && b)) := by
    by_cases h : i<3
    · exact (show ∀j : Fin 3,∀v : Bool,(car v 0).testBit j.val=
        (decide (j.val=1) || (decide (j.val=2) && v)) from by decide) ⟨i,h⟩ b
    have bound : car b 0<2^3 := by cases b <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))),
      decide_eq_false (show ¬i=1 by omega),decide_eq_false (show ¬i=2 by omega)]
    simp
  rw [first]
  cases a
  · simp
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]

variable {T p t : Nat}

theorem literal (a b : Bool) (l : 4≤T) (j : Int) :
    seed T p a b j=
      if j=↑p+↑T then a else if j=↑p-↑T+2 then b else seed T p false false j := by
  unfold seed
  by_cases u : j<↑p-↑T
  · simp [u,show j≠↑p+↑T by omega,show j≠↑p-↑T+2 by omega]
  simp only [if_neg u,seed_bit,show (j-(↑p-↑T)).toNat=2*T ↔ j=↑p+↑T by omega,
    show (j-(↑p-↑T)).toNat=2 ↔ j=↑p-↑T+2 by omega]
  by_cases e : j=↑p+↑T
  · simp [e,show ((↑p+↑T:Int)-(↑p-↑T)).toNat≠1 by omega,show (↑p+↑T:Int)≠↑p-↑T+2 by omega]
  by_cases r : j=↑p-↑T+2
  · simp [r,show ((↑p-↑T+2:Int)-(↑p-↑T)).toNat≠1 by omega,show (↑p-↑T+2:Int)≠↑p+↑T by omega]
  simp [e,r]

theorem flights (p : Nat) (a b : Bool) (l : t+2≤T) :
    run (seed T p a b) t (↑p+↑T-↑t)=a ∧
    run (seed T p a b) t (↑p-↑T+2+↑t)=b := by
  have g : car b t<2^3 := by unfold car;split <;> cases b <;> decide
  have z : (car b t).testBit 2=b := by unfold car;split <;> cases b <;> decide
  have w : (car b t).testBit (2*(T-t))=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show (↑p+↑T-↑t:Int)=↑p-↑T+↑t+↑(2*(T-t):Nat) by omega,
    show (↑p-↑T+2+↑t:Int)=↑p-↑T+↑t+↑(2:Nat) by omega,main,main,separate a b (by omega)]
  simp [-Nat.testBit_zero,Nat.testBit_xor,Nat.testBit_shiftLeft,pulse_head,z,w,show ¬2≥2*(T-t) by omega]

theorem crossing (p : Nat) (a b : Bool) (l : 4≤T) (e : T%2=0) :
    let y := run (seed T p a b) (T-1)
    y (↑p-1)=true ∧ y p= !b ∧ y (↑p+1)=(a ^^ b) := by
  have z (i : Nat) (k : i<3) :
      run (seed T p a b) (T-1) (↑p-1+↑i)=
        ((if b then 5 else 3 : Nat).testBit i ^^ (decide (i=2) && a)) := by
    rw [show (↑p-1+↑i:Int)=↑p-↑T+↑(T-1:Nat)+↑i by omega,main,separate a b (by omega),car,
      if_neg (show ¬(T-1)%2=0 by omega),Nat.testBit_xor,Nat.testBit_shiftLeft,
      show 2*(T-(T-1))=2 by omega]
    by_cases f : i=2
    · simp [-Nat.testBit_zero,f,pulse_head]
    simp [f,show ¬i≥2 by omega]
  dsimp only
  have f := z 0 (by decide)
  have g := z 1 (by decide)
  have h := z 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at f
  rw [Int.natCast_one,Int.sub_add_cancel] at g
  rw [show (↑p-1+↑(2:Nat):Int)=↑p+1 by omega] at h
  rw [f,g,h]
  cases a <;> cases b <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
