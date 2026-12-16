import Rule30.DoubleRelayBobbinTrackPostGlintMeetPinWest

/-! Both physical inputs are individual cells. They travel in
opposite directions and first meet on an equality bit. No other
initial cell depends on either input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

variable {T p t : Nat}

private theorem east_bit (a b : Bool) (l : 4≤T) (i : Nat) :
    (cargo T a b).testBit i=
      if i=2 then a else if i=2*(T-1) then !b else decide (i=1) := by
  have first : (car a 0).testBit i=(if i=2 then a else decide (i=1)) := by
    by_cases e : i<3
    · exact (show ∀j : Fin 3,∀v : Bool,(car v 0).testBit j.val=
        (if j.val=2 then v else decide (j.val=1)) from by decide) ⟨i,e⟩ a
    have bound : car a 0<2^3 := by cases a <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))),
      if_neg (by omega),decide_eq_false (show ¬i=1 by omega)]
  have last : ((!b).toNat <<< (2*(T-1))).testBit i=(decide (i=2*(T-1)) && !b) := by
    cases b <;> simp [Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]
  rw [cargo,east,Nat.testBit_xor,first,last]
  by_cases z : i=2*(T-1)
  · rw [if_neg (by omega),if_neg (by omega),if_pos z,decide_eq_true z,
        decide_eq_false (show ¬i=1 by omega)]
    simp
  rw [if_neg z,decide_eq_false z]
  simp

theorem pins (h : Ready T p) (a b : Bool) (j : Int) :
    install T p a b j=
      if j=↑p-↑T+2 then a else if j=↑p+↑T-2 then !b else install T p false true j := by
  have l := h.long
  have s := h.pos
  by_cases w : j<↑p-↑T
  · simp [install,w,show j≠↑p-↑T+2 by omega,show j≠↑p+↑T-2 by omega]
  have q : (↑(p-1:Nat)-↑(T-1:Nat):Int)=↑p-↑T := by omega
  have f (c d : Bool) : install T p c d j=(cargo T c d).testBit (j-(↑p-↑T)).toNat := by
    rw [install,if_neg w,operand,seed,q,if_neg w]
    rfl
  rw [f,f,east_bit a b l,east_bit false true l]
  simp only [show (j-(↑p-↑T)).toNat=2 ↔ j=↑p-↑T+2 by omega,
    show (j-(↑p-↑T)).toNat=2*(T-1) ↔ j=↑p+↑T-2 by omega]
  split <;> first | rfl | (split <;> rfl)

theorem fly (h : Ready T p) (a b : Bool) (g : t+3≤T) :
    run (install T p a b) t (↑p-↑T+2+↑t)=a ∧
    run (install T p a b) t (↑p+↑T-2-↑t)= !b := by
  have s := h.pos
  have f := flights (p-1) (!b) a (T:=T-1) (t:=t) (by omega)
  rw [right _ _ _ (by omega),right _ _ _ (by omega),operand,
      show (↑p-↑T+2+↑t:Int)=↑(p-1:Nat)-↑(T-1:Nat)+2+↑t by omega,
      show (↑p+↑T-2-↑t:Int)=↑(p-1:Nat)+↑(T-1:Nat)-↑t by omega]
  exact f.symm

/-- Placements selected by input width. The physical delay grows
with the magnitude of the operands' separation. -/
def center (q : Nat) := 208*q-24
def time (q : Nat) := 2*q+2

theorem family (q : Nat) (l : 1≤q) : Ready (time q) (center q) := by
  unfold time center
  constructor
  · omega
  · omega
  unfold Pin.Fits
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
