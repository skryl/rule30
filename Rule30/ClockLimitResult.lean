import Rule30.ClockLimitLetters

/-!
The compiler is a fixed template for the length and threshold,
with one of two literal blocks for each input letter. No function
of several input bits is used in writing any site.
-/
namespace Rule30.ClockLimit
open ForwardLoom
open ForwardLoom.Weave (lower pad)
open ForwardLoom.Weave.Block

/-- Fixed cells, including both backgrounds. Only the input length
and threshold are available to this part of the encoder. -/
def template (m k : Nat) (i : Int) :=
  if i<0 then back (layout m k) (stop m k) i
  else if i<inlet m k then
    lower (erase::train (copies m k)) 17 ((inlet m k-1-i).toNat-147312*m)
  else if i<inlet m k+957 then pad.testBit (i-inlet m k).toNat
  else decide (i=inlet m k+957)

/-- Ordinary position of the upper boundary of the data region. -/
def edge (m k : Nat) : Int := inlet m k-↑(stop m k)

def encode (w : List Bool) (k : Nat) : Row := fun i =>
  let d := edge w.length k-1-i
  if h : 0≤d ∧ d.toNat<147312*w.length then
    letter (w[d.toNat / 147312]'(by omega)) (d.toNat%147312)
  else template w.length k (i+↑(stop w.length k))

theorem compiled (w : List Bool) (k : Nat) : test w k=encode w k := by
  obtain ⟨t,l,f,o,p⟩ := shapes w k
  funext i
  change insert (top (text w) k true) (program (text w)) (length (text w) k)
    (finish (text w) k) (i+↑(finish (text w) k))=_
  rw [insert,Quad.Glider.Courier.paste,f,p,top,Weave.place,o,blocks,l,pin,o]
  let y := i+↑(stop w.length k)
  let d := edge w.length k-1-i
  have e : d=inlet w.length k-1-y := by unfold d edge y;omega
  by_cases z : y<0
  · have huge : 147312*w.length≤d.toNat := by rw [e];unfold inlet;omega
    rw [encode,dif_neg (by change ¬(0≤d ∧ d.toNat<147312*w.length);omega),
      template,if_pos z,if_pos z]
  by_cases small : y<inlet w.length k
  · rw [if_neg z,if_pos small]
    by_cases h : d.toNat<147312*w.length
    · rw [encode,dif_pos (show 0≤d ∧ d.toNat<147312*w.length by omega)]
      have q := one_block w (train (copies w.length k)) d.toNat h
      rw [←e]
      exact q
    rw [encode,dif_neg (show ¬(0≤d ∧ d.toNat<147312*w.length) by omega),
      template,if_neg z,if_pos small,past w _ _ (by rw [←e];omega)]
  rw [if_neg z,if_neg small,encode,dif_neg (show ¬(0≤d ∧ d.toNat<147312*w.length) by omega),
    template,if_neg z,if_neg small]
  simp

theorem read (w : List Bool) (k i : Nat) (hi : i<w.length) :
    encode w k (edge w.length k-789-147312*↑i) = w[i] := by
  let p := edge w.length k-789-147312*↑i
  have e : edge w.length k-1-p=147312*↑i+788 := by unfold p;omega
  change encode w k p=_
  simp only [encode]
  rw [dif_pos (by omega),show (edge w.length k-1-p).toNat%147312=788 by omega,literal]
  simp only [show (edge w.length k-1-p).toNat/147312=i by omega]

theorem west_fixed (w : List Bool) (k : Nat) {i : Int} (hi : i< -6*↑(stop w.length k)) :
    encode w k i=decide (i%2=0) := by
  rw [←compiled]
  have e := (shapes w k).2.2.1
  rw [←e] at hi
  exact west _ _ _ _ hi

theorem east_fixed (w : List Bool) (k : Nat) {i : Int} (hi : edge w.length k+957<i) :
    encode w k i=false := by
  unfold edge at hi
  simp only [encode,edge]
  rw [dif_neg (by omega),template,if_neg (by unfold inlet at hi;omega),
    if_neg (by omega),if_neg (by omega),decide_eq_false_iff_not]
  omega

theorem threshold (w : List Bool) (k : Nat) :
    Rings (encode w k) ↔ w.count true≤k := by rw [←compiled,report]

theorem majority (w : List Bool) :
    Rings (encode w (w.length/2)) ↔ 2*w.count true≤w.length := by
  rw [threshold]
  omega

end Rule30.ClockLimit
