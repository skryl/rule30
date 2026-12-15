import Rule30.HiddenTilePaceGap
import Rule30.HiddenTileAlarm

/-!
A stationary strict comparison. The only source-dependent parts
of the initial row are copies of two fixed, equal-width packets.
The lower timing stripe depends on the input length and threshold.
-/
namespace Rule30.HiddenTile.Balance
open Ruler (frame)
open Pace Pace.Piece

def image (p : Nat) : List Piece → Nat
  | [] => 0
  | b::bs => 2^(width bs)*body b p + image (p+phase b) bs

theorem small (p : Nat) (bs : List Piece) : image p bs<2^(width bs) := by
  induction bs generalizing p with
  | nil => simp [image,width]
  | cons b bs ih =>
    have g := Nat.mul_le_mul_left (2^(width bs)) (parts b p).1
    rw [Nat.mul_succ] at g
    rw [width,Nat.pow_add,Nat.mul_comm,image]
    have z := ih (p+phase b)
    omega

theorem cold {x : Row} {j : Int} {p : Nat} {bs : List Piece}
    (h : Strip x (j-↑(width bs)) (width bs) (image p bs)) : Cold x j p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [width,image] at h
    rw [Cold]
    constructor
    · intro i hi
      have w := h (width bs+i) (by omega)
      rw [Nat.testBit_two_pow_mul_add _ (small _ _),if_neg (by omega),
        show width bs+i-width bs=i by omega,
        show j-↑(span b+width bs)+↑(width bs+i)=j-↑(span b)+↑i by omega] at w
      exact w
    apply ih
    intro i hi
    have w := h i (by omega)
    rw [Nat.testBit_two_pow_mul_add _ (small _ _),if_pos hi,
      show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega] at w
    exact w

def ten (w : List Bool) := w.flatMap (fun b => List.replicate 10 b)
def blanks (m : Nat) := List.replicate m middle
def payload (w : List Bool) := path (ten w)
def part (w : List Bool) (m : Nat) := payload w++blanks m
def line (k : Nat) (w : List Bool) := part w (17*k)
def tail := [middle,middle,middle]
def pieces (k : Nat) (w : List Bool) := line k w++tail

theorem ten_size (w : List Bool) :
    (ten w).length=10*w.length ∧ (ten w).count true=10*w.count true := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    unfold ten at *
    rw [List.flatMap_cons,List.length_append,List.count_append,ih.1,ih.2,
      List.length_replicate,List.length_cons,List.count_cons]
    cases b <;> simp <;> omega

theorem plain (m : Nat) :
    width (blanks m)=78*m ∧ ticks (blanks m)=68*m ∧ offset (blanks m)=0 := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ m ih =>
    unfold blanks at *
    rw [List.replicate_succ,width,ticks,offset,ih.1,ih.2.1,ih.2.2]
    simp only [span,cost,phase]
    exact ⟨by omega,by omega,trivial⟩

theorem shape (w : List Bool) (m : Nat) :
    width (part w m)=8280*w.length+78*m ∧
    ticks (part w m)=7140*w.length+170*w.count true+68*m ∧ offset (part w m)%17=0 := by
  have p := complete (part w m)
  have h := ten_size w
  have g := plain m
  unfold part payload at *
  rw [ticks_append,duration] at p
  rw [width_append,Pace.length,ticks_append,duration]
  omega

def time (k n : Nat) := 68+7140*n+1326*k
def port (k n : Nat) : Int := -↑(time k n)
def launch (k n : Nat) : Int := port k n+158+8280*↑n+78*17*↑k

theorem layout (k : Nat) (w : List Bool) :
    launch k w.length-↑(width (line k w))=port k w.length+158 ∧
    launch k w.length-↑(width (pieces k w))=port k w.length-76 := by
  unfold launch pieces line
  rw [width_append,(shape _ _).1,show width tail=234 by decide]
  omega

def raw (k : Nat) (w : List Bool) : Row := fun i =>
  let d := launch k w.length
  if i<d then (image 0 (pieces k w)).testBit (i-(d-↑(width (pieces k w)))).toNat else
  if i<d+234 then (initial false).testBit (i-d).toNat else lane false 0 (i-d)

theorem installed (k : Nat) (w : List Bool) :
    Installed (raw k w) (launch k w.length) (pieces k w) := by
  constructor
  · apply cold
    intro i hi
    dsimp [raw]
    rw [if_pos (by omega),show
      (launch k w.length-↑(width (pieces k w))+↑i-
        (launch k w.length-↑(width (pieces k w)))).toNat=i by omega]
  intro i hi
  dsimp [raw]
  rw [if_neg (by omega),if_pos (by omega),show
    (launch k w.length+↑i-launch k w.length).toNat=i by omega]

def board (k : Nat) (w : List Bool) : Row := fun i =>
  if i<port k w.length then
    Station.rewind 0 (time k w.length) (port k w.length-i-1).toNat
  else raw k w i

theorem upper (k : Nat) (w : List Bool) (t : Nat) :
    ∀ i≥port k w.length, frame (board k w) t i=frame (raw k w) t i := by
  apply Ruler.same
  intro i hi
  rw [board,if_neg (by omega)]

def detector : Detector where
  start := -12
  pattern := List.ofFn fun i : Fin 13 => mark.testBit i.val
  nonempty := by simp

theorem fires (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ Strip (frame x t) (-12-↑t) 13 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    rw [frame,show (-12:Int)-↑t+↑i+↑t= -12+↑i by omega]
    exact h ⟨i,by simp;omega⟩
  intro h i
  have l : i.val<13 := i.isLt
  have g := h i.val l
  rw [frame,show (-12:Int)-↑t+↑i.val+↑t= -12+↑i.val by omega] at g
  exact g

end Rule30.HiddenTile.Balance
