import Rule30.TrackCrossedOrbit

/-! Move just lane 3 of input slots 2 and 6 to the two western
positions. Keep every other lane. The previous locations are blank
so the input is never duplicated. -/
namespace Rule30.TrackCrossed
open TrackBrake (digit Holds)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 5000

def atIndex (w : Word) (i : Nat) := w[i]?.getD false

def location (i r : Nat) : Int :=
  if 12*i+r=27 then 790 else if 12*i+r=75 then 1623
  else 2464+TrackFork.point 0 i r

def row (w : Word) (j : Int) : Bool :=
  if j<2464 then digit (patch (atIndex w 2) (atIndex w 6)) j
  else
    let n := (j-2464).toNat/830
    if n=27 ∨ n=75 then false else TrackFork.board true 0 w (j-2464)

theorem base (w : Word) :
    Holds (row w) 2464 (patch (atIndex w 2) (atIndex w 6)) := by
  intro j l
  rw [row,if_pos (by omega)]

theorem bounded (w : Word) (j : Int) (h : j<0 ∨ 2464+9960*w.length≤j) :
    row w j=false := by
  rw [row]
  split
  · rw [digit,if_neg (by omega)]
  dsimp only
  split
  · rfl
  apply TrackFork.finite
  rw [show TrackBrake.pitch (0+1)=830 by rfl]
  omega

theorem insertion (a b : Bool) :
    digit (patch a b) 790=a ∧ digit (patch a b) 1623=b := by
  decide +revert +kernel

theorem lead_unchanged (a b : Bool) (n : Nat) (l : n≠790) :
    (lead a).testBit n=(lead b).testBit n := by
  have g (c : Bool) : (c.toNat <<< 790).testBit n=false := by
    cases c
    · simp
    rw [Bool.toNat_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false (by omega)]
  rw [lead,lead,Nat.testBit_or,Nat.testBit_or,g,g]

theorem fixed (a b c d : Bool) (j : Int) (l : j≠790) (r : j≠1623) :
    digit (patch a b) j=digit (patch c d) j := by
  by_cases g : 0≤j
  · rw [digit,digit,if_pos g,if_pos g,patch,patch,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,lead_unchanged a c _ (by omega),
      lead_unchanged b d _ (by omega)]
  rw [digit,digit,if_neg g,if_neg g]

theorem shift (i r : Nat) : TrackFork.point 0 i r=830*(12*(i:Int)+r)+790 := by
  unfold TrackFork.point TrackBrake.place
  rw [show TrackBrake.pitch (0+1)=830 by rfl,show 2*TrackBrake.stop (0+1)+16=790 by rfl]
  omega

variable {w : Word} {i r : Nat} {a : Bool}

theorem other (g : w[i]?=some a) (l : r<12) (u : 12*i+r≠27) (v : 12*i+r≠75) :
    TrackFork.Covers (row w) (location i r) 0 (TrackBrake.depth 1 i)
      (TrackBrake.raw a r) (TrackFork.enable true r) (TrackFork.gate 0 i) := by
  intro j s t
  have d : (TrackBrake.stop (0+1))=387 := rfl
  rw [d] at s
  have b := shift i r
  rw [location,if_neg u,if_neg v,row,if_neg (by omega)]
  dsimp only
  rw [if_neg (by omega),show 2464+TrackFork.point 0 i r+j-2464=TrackFork.point 0 i r+j by omega]
  exact TrackFork.slot g l _ (by omega) t

theorem input (g : w[i]?=some a) (l : r<12) :
    row w (location i r)=TrackBrake.raw a r := by
  by_cases u : 12*i+r=27
  · obtain ⟨rfl,rfl⟩ : i=2 ∧ r=3 := by omega
    rw [show location 2 3=790 by rfl,base w 790 (by decide),(insertion _ _).1,
      atIndex,g,Option.getD_some]
    cases a <;> rfl
  by_cases v : 12*i+r=75
  · obtain ⟨rfl,rfl⟩ : i=6 ∧ r=3 := by omega
    rw [show location 6 3=1623 by rfl,base w 1623 (by decide),(insertion _ _).2,
      atIndex,g,Option.getD_some]
    cases a <;> rfl
  have h := other g l u v 0 (by omega) (by omega)
  simpa [TrackFork.inlet_bit] using h

end Rule30.TrackCrossed
