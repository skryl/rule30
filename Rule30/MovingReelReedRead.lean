import Rule30.MovingReelReedAlarm

/-!
Read every frame by the same rule. The output uses every present
letter on site 6. No external parity test is applied to this pin.
Site 5 carries the unfiltered frame on the way in.
-/
namespace Rule30.MovingReel.Reed
open DoubleRelay.Bobbin.Track (Alphabet)
open HiddenTile.Ivy.Fifo (Word)
open Spool (Frames block value width)
open Center.Reverse (word)

def receiver (z : Row) (i : Nat) :=
  let y := run z (66*i+41)
  decide (word y (-9) 15=0x5554) && y 6

def sender (z : Row) (i : Nat) := run z (66*i+32) 5

theorem outBits (u : List Slot) (i : Nat) :
    receiver (board u) i=true ↔ (u.map result)[i]?=some true := by
  dsimp only [receiver]
  rw [Bool.and_eq_true,decide_eq_true_eq,←mark,←hit,allTimes (ready u)]
  constructor
  · rintro ⟨j,h,e⟩;rwa [show i=j by omega]
  intro h;exact ⟨_,h,rfl⟩

theorem inBits (u : List Slot) {i : Nat} (l : i<u.length) :
    sender (board u) i=true ↔ (u.map Prod.fst)[i]?=some true := by
  rw [sender,(visit (ready u) (List.getElem?_eq_getElem l)).1,List.getElem?_map,
    List.getElem?_eq_getElem l]
  simp

theorem direct (w : Word) (i : Nat) :
    (space w)[2*i]?=w[i]? := by
  induction w generalizing i with
  | nil => simp [space]
  | cons x w ih =>
    cases i with
    | zero => rfl
    | succ i => rw [Nat.mul_succ];exact ih i

variable {α : Type} (a : Alphabet α) (flag : α → Bool) {i j : Nat}

def data (i j : Nat) := stride a*i+(3+2*j)

theorem bit (w : Frames α) (i : Nat) (l : j<width a) :
    (stream a flag w)[data a i j]?=some true ↔ value a w[i]?.join j=true := by
  induction w generalizing i with
  | nil => simp [stream,value]
  | cons x w ih =>
    rw [stream,List.flatMap_cons,←stream,data]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [size];unfold stride;omega),
        show 3+2*j=2*j+1+1+1 by omega]
      change (space (block a x))[2*j]?=some true ↔ value a x j=true
      rw [direct,block,List.getElem?_map,List.getElem?_range l];simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [size,Nat.mul_succ];omega),size,Nat.mul_succ,
        show stride a*i+stride a+(3+2*j)-stride a=data a i j by unfold data;omega,
        List.getElem?_cons_succ,ih]

theorem outgoing (w : Frames α) (i : Nat) (l : j<width a) :
    receiver (row a flag w) (data a i j)=value a (mask false w)[i]?.join j := by
  rw [row,Bool.eq_iff_iff,outBits,projected,bit a flag _ i l]

theorem incoming (w : Frames α) (e : i<w.length) (l : j<width a) :
    sender (row a flag w) (data a i j)=value a w[i]?.join j := by
  have g := Nat.mul_le_mul_left (stride a) e
  rw [Nat.mul_succ] at g
  rw [row,Bool.eq_iff_iff,inBits _ (by rw [count];unfold data stride at *;omega),
    schedule,bit a flag _ i l]

def check (pin : Nat → Bool) (i : Nat) (x : α) :=
  (List.range (width a)).all (fun j=>pin (data a i j) == value a (some x) j)

def read (pin : Nat → Bool) (i : Nat) := a.all.find? (check a pin i)

theorem symbol {x : Option α} {pin : Nat → Bool}
    (e : ∀j<width a,pin (data a i j)=value a x j) : read a pin i=x := by
  have h : check a pin i=Spool.check a (Spool.row a [x]) 0 := by
    funext y
    rw [Bool.eq_iff_iff,check,Spool.check,List.all_eq_true,List.all_eq_true]
    exact forall_congr' (fun j=>forall_congr' (fun l=>by
      rw [e j (List.mem_range.mp l),Spool.station a _ _ (List.mem_range.mp l) _ (by decide)]
      exact Iff.rfl))
  rw [read,h,←Spool.read,Spool.readRow];rfl

theorem output (w : Frames α) (i : Nat) :
    read a (receiver (row a flag w)) i=(mask false w)[i]?.join :=
  symbol a (fun _ l=>outgoing a flag _ _ l)

theorem input (w : Frames α) (e : i<w.length) :
    read a (sender (row a flag w)) i=w[i]?.join :=
  symbol a (fun _ l=>incoming a flag _ e l)

end Rule30.MovingReel.Reed
