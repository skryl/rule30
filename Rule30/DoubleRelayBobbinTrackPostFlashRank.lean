import Rule30.DoubleRelayBobbinTrackPostFlash

/-! Pruning certificate for the nine-site window. Rank-zero words
trigger the test. Ranks 1 to 11 must decrease to the left in time
when their upper nibble is zero, to the right otherwise. Rank 12
follows one of two phase laws on the western four cells. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Rank
open Center (driven)
open Center.Reverse (word short)
set_option Elab.async false

def table : Nat := 0x11110000bc0300110000110300004c0011110000bc010014000013110000110011110000bc0100110000110800000100111100000204000a0000ac11000011008c0100000106000100002c0100000200026c0000bc01000500007c1c0000010001020000bc12003c000001120000020007120000bc0100030000129c0000010011001100bc000100000000000000000011001100bc00160000000000000000001100110001000200000000000000000011001100bc00010000000000000000001200010001001200000000000000000012001500bc000100000000000000000001000400bc005c00000000000000000013000200bc000100000000000000000011110000bc0300110000110300004c0011110000bc010014000013110000110011110000bc0100110000110800000100111100000204000a0000ac11000011008c0100000106000100002c0100000200026c0000bc01000500007c1c0000010001020000bc12003c000001120000020007120000bc0100030000129c0000010005000200bc00010000000000000000000c000200bc000b0000000000000000000100090001001200000000000000000002001200bc00010000000000000000001100110001001300000000000000000011001100bc000100000000000000000011001100bc001600000000000000000011001100bc00010000000000000000
def tag (w : Nat) := (table >>> (8*w)) % 256
def rank (w : Nat) := tag w % 16
def state (w : Nat) := tag w / 16
def west (p : Nat) := ((0xa43e4d80743e : Nat) >>> (4*p)) % 16
def jump (p k : Nat) := if p=11 then 11 else (p+k)%11

def rated (w : Nat) : Prop :=
  (reject (w.testBit 0) (w.testBit 1) (w.testBit 3) (w.testBit 7)=false → 0<rank w) ∧
  (12≤rank w → state w≤11 ∧ w%16=west (state w))

def follows (w v : Nat) : Prop :=
  (0<rank w → rank w<12 → 0<state w → rank v<rank w) ∧
  (0<rank v → rank v<12 → state v=0 → rank w<rank v) ∧
  (12≤rank w → 12≤rank v → state v=jump (state w) 1)

private instance (w : Nat) : Decidable (rated w) := by unfold rated; infer_instance
private instance (w v : Nat) : Decidable (follows w v) := by unfold follows; infer_instance

set_option maxRecDepth 4096 in
theorem labels : ∀w : Fin 512, rated w.val := by decide +kernel

set_option maxRecDepth 8192 in
theorem edges : ∀w : Fin 1024, ∀b : Bool,
    follows (w.val%512) (driven w.val b%512) := by decide +kernel

def block (x : Row) (t : Nat) := word (run x t) (-5) 9

theorem init (x : Row) (t : Nat) : rated (block x t) :=
  labels ⟨block x t,short ..⟩

theorem next (x : Row) (t : Nat) : follows (block x t) (block x (t+1)) := by
  have e := Center.Masks.word_next (run x t) (-6) 9
  rw [show (-6:Int)+1= -5 by decide] at e
  rw [block,block,run,e,←Center.Reverse.crop (run x t) (-5) 9]
  exact edges ⟨word (run x t) (-5) 10,short ..⟩ (run x t (-6))

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Rank
