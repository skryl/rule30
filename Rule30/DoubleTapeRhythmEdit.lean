import Rule30.DoubleTapeRhythmGate

/-! A single-cell experiment isolates the influence of one physical
selector result on the next. The altered branch reenters the same
stationary gate after the measurement. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Lanes Ruler
open Rule30.Plan.Packed (ones ones_bit update)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def flip (x : Row) (i : Int) : Row := fun j => if j=i then !(x j) else x j

/-- The altered orbit at tick five. For one of the sixteen lower
words we change the inverse output at tick four instead. -/
def branch (x : Row) (a : Int) : Row :=
  if state x a%16=8 then Rule30.step (flip (run x 4) (a+9))
  else flip (run x 5) (a+8)

namespace Lanes

def toggle (z i : Nat) := z ^^^ (ones 2048 <<< (2048*i))

def middle (u : Nat) :=
  if u%16=8 then update 2048 (toggle (advance (seed u) 4) 16)
  else toggle (advance (seed u) 5) 14

def edited (u : Nat) := advance (middle u) 6

theorem View.flip {x : Row} {a : Int} {m z n : Nat} (h : View x a m z n)
    (hm : m<2048) (i : Nat) : View (Rhythm.flip x (a+i)) a m (toggle z i) n := by
  intro k hk
  have e := h k hk
  rw [toggle,Rule30.Plan.Packed.bit,Nat.testBit_xor,Nat.testBit_shiftLeft,
    ones_bit,Rhythm.flip]
  rw [Rule30.Plan.Packed.bit] at e
  rw [e]
  by_cases eq : k=i
  · subst k
    simp [hm,show 2048*i+m-2048*i=m by omega]
  rw [if_neg (by omega)]
  rcases Nat.lt_or_gt_of_ne eq with less|more
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  rw [decide_eq_false (show ¬ 2048*k+m-2048*i<2048 by omega),Bool.and_false,Bool.xor_false]

theorem changed {x : Row} {a : Int} {m : Nat}
    (h : View x (a-11) m (seed (state x a)) 36) (hm : m<2048) :
    View (branch x a) (a-6) m (middle (state x a)) 26 := by
  rw [branch,middle]
  split
  · have z := (h.after (n:=28) (t:=4)).flip hm 16
    have f := z.after (n:=26) (t:=1)
    rw [show a-11+↑(4:Nat)+↑(16:Nat)=a+9 by omega,
      show a-11+↑(4:Nat)+↑(1:Nat)=a-6 by omega] at f
    exact f
  have z := (h.after (n:=26) (t:=5)).flip hm 14
  rw [show a-11+↑(5:Nat)+↑(14:Nat)=a+8 by omega,
    show a-11+↑(5:Nat)=a-6 by omega] at z
  exact z

set_option maxHeartbeats 4000000 in
theorem check (u : Fin 32) (off : selected u.val=false) :
    block (middle u.val) 14 1=ones 2048 ∧
    block (edited u.val) 0 9=solid 302 9 ∧
    accepts (block (edited u.val) 9 5) 0x47474747 5=ones 2048 := by
  decide +revert +kernel

end Lanes

variable {x : Row} {a : Int}

theorem branch.lower (x : Row) (a : Int) (i : Int) (hi : i<a+6) :
    branch x a i=run x 5 i := by
  rw [branch]
  split
  · change Rule30.step _ _=Rule30.step _ _
    rw [Rule30.step,Rule30.step,flip,flip,flip,if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
  rw [flip,if_neg (by omega)]

private theorem renewed (h : Core x a) : Queue.Flare.Base (run (branch x a) 6) a 56 := by
  intro i hi
  have eq : frame (branch x a) 6 (i-6)=frame (run x 5) 6 (i-6) :=
    light_cone (fun _ _ lt => branch.lower _ _ _ (by omega))
  rw [frame,frame,←run_add,show i-6+↑(6:Nat)=i by omega] at eq
  exact eq.trans (h.cycle.1.1 i hi)

theorem Core.redirect (h : Core x a) (off : data x a=false) :
    let y := branch x a
    y (a+8)=true ∧ Core (run y 6) a ∧ data (run y 6) a=false := by
  obtain ⟨m,hm,z⟩ := h.view
  have mid := Lanes.changed z hm
  have fin := mid.after (t:=6) (n:=14)
  rw [show a-6+↑(6:Nat)=a by omega] at fin
  have r : View (run (branch x a) 6) a m (edited (state x a)) 14 := fin
  obtain ⟨high,low,safe⟩ := Lanes.check ⟨state x a,state.small ..⟩
    ((state.data ..).trans off)
  dsimp only at high low safe ⊢
  refine ⟨?_,⟨renewed h,?_⟩,?_⟩
  · rw [show a+8=a-6+↑(14:Nat) by omega,←mid _ (by decide),
      ←show 14+0=14 by rfl,←block_bit hm (show 0<1 by decide),high,
      Rule30.Plan.Packed.bit,Nat.mul_zero,Nat.zero_add,ones_bit,decide_eq_true hm]
  · intro i hi
    rw [←r _ (by omega),←Nat.zero_add i,←block_bit hm (show i<9 from hi),low,
      solid_bit hm hi,Nat.zero_add]
  have u := congrArg (fun q => Nat.testBit q m) safe
  have e (i : Nat) (hi : i<5) :
      Rule30.Plan.Packed.bit 2048 (block (edited (state x a)) 9 5) i m =
        (state (run (branch x a) 6) a).testBit i := by
    rw [block_bit hm hi,r _ (by omega),state,word_bit _ _ hi,
      show a+↑(9+i:Nat)=a+9+i by omega]
  dsimp only at u
  rw [accepts_bit hm _ e,Nat.mod_eq_of_lt (state.small ..),
    ones_bit,decide_eq_true hm] at u
  have table (v : Fin 32) : (0x47474747:Nat).testBit v.val=true → selected v.val=false := by
    decide +revert +kernel
  rw [←state.data]
  exact table ⟨_,state.small ..⟩ u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
