import Rule30.GridLogicTail

/-! Count successful intervention tests for each program, in parallel. -/
namespace Rule30.Grid.Logic
open Plan.Packed (ones ones_bit)

def threshold (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => ones lanes
  | 0, _+1 => 0
  | n+1, k+1 => threshold f n (k+1) ||| (f n &&& threshold f n k)

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n+(f n).toNat

theorem threshold_bit (f : Nat → Nat) (j : Key) (n k : Nat) :
    (threshold f n k).testBit j.val=true ↔ k≤count (fun i => (f i).testBit j.val) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [threshold,ones_bit,show j.val<lanes from j.isLt]
    | succ k => simp [threshold,count]
  | succ n ih =>
    cases k with
    | zero => simp [threshold,ones_bit,show j.val<lanes from j.isLt]
    | succ k =>
      rw [threshold,count,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
        ih,ih]
      cases (f n).testBit j.val <;> simp only [Bool.toNat] <;> simp <;> omega

def inputAt (i : Nat) : Input := ⟨i%16,by omega⟩

def low (p : Library) (i : Nat) :=
  slice (result p (inputAt i) 39 48 3) 2 ^^^ ones lanes

theorem low_column (p : Library) (i : Nat) (k : Key) (w : Wire.Digits) :
    (low p i).testBit k.val= !run (board p 39 k (inputAt i) w) 48 2 := by
  have f := slice_bit p 39 k (inputAt i) w 48 3 2 (by decide)
  rw [show -(↑(39:Nat):Int)-9+↑(48:Nat)+↑(2:Nat)=2 by decide] at f
  rw [low,Nat.testBit_xor,f,ones_bit,decide_eq_true (show k.val<lanes from k.isLt),
    Bool.xor_true]

theorem counted (p : Library) (h : threshold (low p) 16 8=ones lanes)
    (k : Key) (w : Wire.Digits) :
    8≤count (fun i => !run (board p 39 k (inputAt i) w) 48 2) 16 := by
  have e := (threshold_bit (low p) k 16 8).mp
  rw [h,ones_bit,decide_eq_true (show k.val<lanes from k.isLt)] at e
  have f : (fun i => (low p i).testBit k.val)=
      fun i => !run (board p 39 k (inputAt i) w) 48 2 := funext fun i => low_column p i k w
  rw [f] at e
  exact e rfl

end Rule30.Grid.Logic
