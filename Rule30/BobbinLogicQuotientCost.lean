import Rule30.BobbinLogicQuotientSource

/-! In the raw input, each additional unit in any one of the six
registers contributes exactly one thirty-bit block. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false

def field (r : Digit) (n : Nat) :=
  (List.replicate n (Spool.stream [r])).flatten

theorem field_eq (r : Digit) (n : Nat) :
    Spool.stream (Reel.ticks r n) = field r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Reel.ticks,rep,Spool.join,←Reel.ticks,ih,field,field,
      List.replicate_succ,List.flatten_cons]

def dataAt (k : Nat) (f : Words) (j : Digit) :=
  field 1 (layout (origin k) f j) ++ Spool.stream (spacer k)

theorem shape (k m : Nat) (f : Words) :
    program k m f =
      Spool.stream (left k [4]) ++ field 4 m ++ Spool.stream (guard k) ++
      dataAt k f 0 ++ dataAt k f 1 ++ dataAt k f 2 ++ dataAt k f 3 ++ dataAt k f 4 ++
      Fifo.load Spool.endPiece := by
  change Spool.input (left k [4] ++ Reel.ticks 4 m ++ store k f)=_
  rw [Spool.input,Fifo.load,List.flatMap_append,←Spool.stream]
  simp only [store,banks,sectionAt,dataAt,Spool.join,field_eq,Fifo.load,List.append_assoc]

def sum (f : Words) := f 0 + f 1 + f 2 + f 3 + f 4
def none : Words := fun _ => 0

theorem balance (k : Nat) (f : Words) :
    sum (layout (origin k) f) = sum (layout (origin k) none) + sum f := by
  have e : origin k=0 ∨ origin k=4 := by cases k <;> simp [origin]
  rcases e with a|a <;> rw [a]
  · change (f 1+1 + (f 0+4) + (f 4+4) + (f 3+3) + (f 2+1))=13+sum f
    unfold sum;omega
  · change (f 2+1 + (f 1+4) + (f 0+4) + (f 4+2) + (f 3+2))=13+sum f
    unfold sum;omega

theorem padding (k : Nat) : sum (layout (origin k) none)=13 := by
  cases k <;> rfl

theorem cost (k m : Nat) (f : Words) :
    (program k m f).length=30*((left k [4]).length + (guard k).length +
      5*(spacer k).length + 13 + m + sum f) + 16 := by
  have a := balance k f
  rw [padding] at a
  unfold sum at a
  change (Spool.input (left k [4] ++ Reel.ticks 4 m ++ store k f)).length=_
  rw [Spool.input,Fifo.load.length,List.length_append,Spool.sizePack,
    show Spool.endPiece.length=3 by rfl]
  simp only [store,banks,sectionAt,List.length_append,Reel.ticks_size,sum]
  omega

theorem increment (k m : Nat) (f : Words) :
    (program k m f).length=(program k 0 none).length+30*(m+sum f) := by
  rw [cost,cost,show sum none=0 by rfl]
  omega

theorem budget (k m : Nat) (f : Words) :
    (program k m f).length ≤ 30*(225*((9*k+11)/2)^3 + 193 + m + sum f) + 16 := by
  have a := Drift.size (Drift.flat (dates k).length) (dates k) [4]
    (by rw [Drift.flat,List.length_replicate])
  have b := Drift.cost false (stem k)
  have c := Drift.deposit_size (stem k).length [3]
  change (left k [4]).length ≤ _ at a
  change (guard k).length ≤ _ at b
  change (spacer k).length ≤ _ at c
  rw [Drift.flat,List.length_replicate,length_dates,List.length_singleton,Nat.mul_one,
    show 9*k+10+1=9*k+11 by omega] at a
  rw [length_stem] at b
  rw [length_stem,List.length_singleton,Nat.mul_one] at c
  have d := Nat.pow_le_pow_left (show (9*k+9+1)/2 ≤ (9*k+11)/2 by omega) 3
  have e (n : Nat) : Drift.price n ≤ 30 := by rw [Drift.price];split <;> decide
  have h := e (9*k+9)
  have g := e (9*k+10)
  rw [cost]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
