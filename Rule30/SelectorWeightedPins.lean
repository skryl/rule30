import Rule30.SelectorWeighted

/-!
Reading one literal per cell. Increasing its weight expands
a fixed field following that cell. No input is repeated.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}

def slotBase := image (Write.slot true (fun _ => false))

theorem pictureSlot (s : Tape) (i : Nat) : image (Write.slot true s) i=
    if i<152 then slotBase i else image s (i-152) := by
  have g : Field.width Write.suffix=118 := rfl
  simp only [slotBase,Write.slot,image_load,image_prefix,g]
  by_cases l : i<34
  · simp only [if_pos l,if_pos (show i<152 by omega)]
  simp only [if_neg l,show i-34<118 ↔ i<152 by omega,
    show i-34-118=i-152 by omega]
  split <;> rfl

def bankBase (m : Nat) := image (bank m (fun _ => false))

theorem pictureBank (m : Nat) (s : Tape) (i : Nat) : image (bank m s) i=
    if i<152*m then bankBase m i else image s (i-152*m) := by
  unfold bankBase
  induction m generalizing i with
  | zero => simp [bank]
  | succ m ih =>
    rw [bank,bank,pictureSlot,pictureSlot,Nat.mul_succ]
    by_cases l : i<152
    · simp only [if_pos l,if_pos (show i<152*m+152 by omega)]
    simp only [if_neg l,ih (i-152),show i-152<152*m ↔ i<152*m+152 by omega,
      show i-152-152*m=i-(152*m+152) by omega]

def pieceBase (m : Nat) := image (piece m false (fun _ => false))

theorem picturePiece (m : Nat) (b : Bool) (s : Tape) (i : Nat) : image (piece m b s) i=
    if i<lane m then if i=195 then b else pieceBase m i else image s (i-lane m) := by
  simp only [pieceBase,piece,fast_draw,Bool.not_not,lane]
  by_cases l : i<178
  · simp only [if_pos l,if_pos (show i<534+152*m by omega),if_neg (show i≠195 by omega)]
  by_cases r : i-178<178
  · simp only [if_neg l,if_pos r,if_pos (show i<534+152*m by omega),
      show i-178=17 ↔ i=195 by omega]
    split <;> rfl
  by_cases h : i-178-178<178
  · simp only [if_neg l,if_neg r,if_pos h,if_pos (show i<534+152*m by omega),
      if_neg (show i≠195 by omega)]
  simp only [if_neg l,if_neg r,if_neg h,pictureBank,
    if_neg (show i≠195 by omega),show i-178-178-178<152*m ↔ i<534+152*m by omega,
    show i-178-178-178-152*m=i-(534+152*m) by omega]
  split <;> rfl

def pins : List Nat → Nat → Option Nat
  | [],_ => none
  | m::w,i => if i<lane m then if i=195 then some 0 else none
              else (pins w (i-lane m)).map Nat.succ

theorem drawLine (w : List Nat) (s : Tape) (i : Nat) :
    Wire (pins w i) (fun a => image (line w a s) i) := by
  induction w generalizing i with
  | nil => exact constant (image (slow false s) i)
  | cons m w ih =>
    simp only [pins,line,picturePiece]
    by_cases l : i<lane m
    · simp only [if_pos l]
      split
      · exact fun _ => rfl
      exact constant _
    simp only [if_neg l]
    have h := ih (i-lane m)
    cases t : pins w (i-lane m) with
    | none =>
      rw [t] at h
      exact fun a b => h (drop a 1) (drop b 1)
    | some j =>
      rw [t] at h
      intro a
      have z := h (drop a 1)
      change image (line w (drop a 1) s) (i-lane m)=a (j+1)
      exact z.trans (by rw [drop,Nat.add_comm 1 j])

def offset (w : List Nat) (j : Nat) := 534*j+152*(w.take j).sum+195

theorem wires (w : List Nat) (i j : Nat) :
    pins w i=some j ↔ j<w.length ∧ i=offset w j := by
  induction w generalizing i j with
  | nil => simp [pins]
  | cons m w ih =>
    rw [pins,List.length_cons]
    by_cases l : i<lane m
    · rw [if_pos l]
      split <;> cases j <;> simp [offset] <;> unfold lane at l <;> omega
    rw [if_neg l]
    cases j with
    | zero => simp [offset];unfold lane at l;omega
    | succ j =>
      have e : offset (m::w) (j+1)=lane m+offset w j := by
        simp [offset,lane]
        omega
      have r : (pins w (i-lane m)).map Nat.succ=some (j+1) ↔ pins w (i-lane m)=some j := by
        cases pins w (i-lane m) <;> simp
      rw [e,r,ih]
      have u : 0<lane m := by unfold lane;omega
      omega

end Rule30.Selector.Weighted
