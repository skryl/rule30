import Rule30.PairMachine

/-!
A two-wire launch. The four input rows have the same program and
exterior. They differ only at two raw cells, separated by two sites.
After 687 ticks both input values reach the traveling register pair.
-/
namespace Rule30.Rotor.Front.Pair.Launch
open Ruler
open Pulse (address place address_place place_address)

def pad : Nat := 0x5726492c0c14874df0a5918583838771d4a5472f78bf497343c6659816c091ba9746e593e9e72db0595514f838fc45d4a0b3c4e7294451611606cd643a57004477dbd571a96d39c895c692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2579a4af3495e692bcd2

def wire (x y : Bool) := pad ||| (x.toNat <<< 863) ||| (y.toNat <<< 865)

def preload (p : Program) (d : Nat) : Bool :=
  material p 0 d ^^ frame (fun j =>
    if j< -2457 then
      if _h : address j<d then preload p (address j) else false
    else (wire false false).testBit (j+2457).toNat) 687 (place d)
termination_by d

def prepared (p : Program) (x y : Bool) : Row := fun j =>
  if j< -2457 then preload p (address j) else (wire x y).testBit (j+2457).toNat

def computer (p : Program) (x y : Bool) := shift (prepared p x y) (-1769)

private theorem loaded (p : Program) (d : Nat) :
    frame (prepared p false false) 687 (place d)=material p 0 d := by
  let z : Row := fun j =>
    if j< -2457 then
      if _h : address j<d then preload p (address j) else false
    else (wire false false).testBit (j+2457).toNat
  have u : ∀ k, place d<k → prepared p false false k=z k := by
    intro k hk
    unfold prepared z
    split
    · rw [dif_pos (by unfold address;unfold place at hk;omega)]
    rfl
  have a := Pulse.unique u 687
  have low : place d< -2457 := by unfold place;omega
  have b : z (place d)=false := by simp [z,low,address_place]
  have v : prepared p false false (place d)=preload p d := by simp [prepared,low,address_place]
  rw [v,b,Bool.xor_false] at a
  have w : preload p d=(material p 0 d ^^ frame z 687 (place d)) := by rw [preload]
  rw [w] at a
  exact (show ∀ u v x : Bool, (u ^^ x)=(v ^^ x) → u=v by decide) _ _ _ a

private def key (x y : Bool) := if x then if y then 35 else 32 else if y then 6 else 35

private def Checked (x y : Bool) :=
  let z := evolve (wire x y) 687
  let s := (x,y)
  safe 2 (wire x y) (wire false false) 687=true ∧
  LowEq z (head s) (span s) ∧
  key x y<(group s).count ∧
  ((z >>> span s) &&& mask (group s).width)=(group s).word (key x y)

private instance (x y : Bool) : Decidable (Checked x y) := by unfold Checked;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem table (x y : Bool) : Checked x y := by
  cases x <;> cases y <;> decide +kernel

theorem packed (p : Program) (x y : Bool) : Packed (prepared p x y) (-2457) (wire x y) := by
  intro i
  rw [prepared,if_neg (by omega),show ((-2457:Int)+i+2457).toNat=i by omega]

private theorem barrier (p : Program) (x y : Bool) {t : Nat}
    (lt : t<687) (j : Int) (lo : -2457≤j) (hi : j≤ -2456) :
    frame (prepared p x y) t j=frame (prepared p false false) t j := by
  have z := (earlier (table x y).1 t lt).read (j+2457).toNat (by omega)
  rw [← (packed p _ _).after _ _,← (packed p _ _).after _ _,
    show (-2457:Int)+↑(j+2457).toNat=j by omega] at z
  exact z

theorem loaded_all (p : Program) (x y : Bool) (j : Int) (lo : j< -2457) :
    frame (prepared p x y) 687 j=material p 0 (address j) := by
  have same (t : Nat) (le : t≤687) (k : Int) (lt : k< -2457) :
      frame (prepared p x y) t k=frame (prepared p false false) t k := by
    induction t generalizing k with
    | zero => rw [origin,origin,prepared,prepared,if_pos lt,if_pos lt]
    | succ t ih =>
      have around (s : Int) (u : s≤ -2456) :
          frame (prepared p x y) t s=frame (prepared p false false) t s := by
        by_cases l : s< -2457
        · exact ih (by omega) _ l
        exact barrier _ _ _ (by omega) _ (by omega) u
      rw [add,add,tick,tick,around _ (by omega),around _ (by omega),around _ (by omega)]
  rw [same _ (by decide) _ lo,← loaded,place_address lo]

theorem activate (p : Program) (x y : Bool) :
    Active p 0 (x,y) (frame (prepared p x y) 687) := by
  obtain ⟨_,e,l,g⟩ := table x y
  refine ⟨⟨fun i hi => ?_,_,l,fun i hi => ?_⟩,loaded_all p x y⟩
  · exact ((packed p x y).after _ i).trans (e.read _ hi)
  rw [← g,Nat.testBit_and,Nat.testBit_shiftRight,
      show mask (group (x,y)).width=Rule30.Plan.Packed.ones _ by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true,
      show (-2457:Int)+↑(span (x,y))+i= -2457+↑(span (x,y)+i:Nat) by omega,
      (packed p x y).after]

theorem inputs (p : Program) (x y : Bool) :
    computer p x y 175=x ∧ computer p x y 177=y := by
  rw [computer,shift,shift,prepared,prepared,if_neg (by decide),if_neg (by decide)]
  cases x <;> cases y <;> decide +kernel

private theorem away (b : Bool) {i n : Nat} (ne : i≠n) :
    (b.toNat <<< n).testBit i=false := by
  rw [Nat.testBit_shiftLeft]
  by_cases le : n≤i
  · have a : b.toNat<2^1 := by cases b <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
          (Nat.pow_le_pow_right (by decide) (by omega))),Bool.and_false]
  simp [le]

theorem independent (p : Program) (x y u v : Bool) (j : Int)
    (hx : j≠175) (hy : j≠177) : computer p x y j=computer p u v j := by
  unfold computer shift prepared
  split
  · rfl
  have a : (j+ -1769+2457).toNat≠863 := by omega
  have b : (j+ -1769+2457).toNat≠865 := by omega
  simp only [wire,Nat.testBit_or,away x a,away y b,away u a,away v b]

end Rule30.Rotor.Front.Pair.Launch
