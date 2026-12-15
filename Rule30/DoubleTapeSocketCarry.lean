import Rule30.DoubleTapeSocketBranch

/-! A single 16-cell helper routes a genuine carry from the live
low pair to the input of an arbitrary-length borrow chain. Nothing
below that input has yet been affected by the geometric zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer rawPair gateWord)
open Center (word_bit)
open Center.Reverse (short)
set_option Elab.async false

def Ready (x : Row) := Fits (frame x 5910) 166 16 3210

private def input (a b h : Bool) :=
  (3210 ||| ((2*b.toNat+a.toNat) <<< 16)) ||| (gateWord false true false h <<< 18)

set_option maxHeartbeats 3000000 in
private theorem table (a b h : Bool) (s : Fin 16) :
    let w := evolve (input a b h ||| (s.val <<< 38)) 20
    w.testBit 0=(h && decide (rawPair b a=3)) ∧ w.testBit 1=true := by
  decide +revert +kernel

variable {x y : Row} {n m : Nat} {h : Bool}

private theorem relay (s : Fits x 166 16 3210)
    (f : Fits x 184 20 (gateWord false true false h)) :
    frame x 20 166=(h && decide (value x=3)) ∧ frame x 20 167=true := by
  let a := x 182
  let b := x 183
  let v := Center.Reverse.word x 204 4
  have hv : v<16 := short ..
  have low : Fits x 182 2 (2*b.toNat+a.toNat) := by
    have bits (a b : Bool) :
        (2*b.toNat+a.toNat).testBit 0=a ∧ (2*b.toNat+a.toNat).testBit 1=b := by
      decide +revert +kernel
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact (bits a b).1.symm
    exact (bits a b).2.symm
  have first : Fits x 166 18 (3210 ||| ((2*b.toNat+a.toNat) <<< 16)) :=
    s.join low (by decide)
  have mid : Fits x 166 38 (input a b h) :=
    first.join f (by cases a <;> cases b <;> decide)
  have top : Fits x 204 4 v := fun _ hi => (word_bit _ _ hi).symm
  let w := input a b h ||| (v <<< 38)
  have all : Fits x 166 42 w :=
    mid.join top (by cases a <;> cases b <;> cases h <;> decide)
  let y : Row := fun j => w.testBit (j-166).toNat
  have p : Packed y 166 w := by
    intro i
    unfold y
    rw [show ((166:Int)+i-166).toNat=i by omega]
  have eq (i : Nat) (hi : i<2) :
      frame x 20 (166+i)=(evolve w 20).testBit i := by
    rw [←p.after]
    apply light_cone
    intro j lo top
    have e := (all (j-166).toNat (by omega)).trans (p (j-166).toNat).symm
    rwa [show (166:Int)+↑(j-166).toNat=j by omega] at e
  obtain ⟨cmd,guard⟩ := table a b h ⟨v,hv⟩
  exact ⟨(eq 0 (by decide)).trans cmd,(eq 1 (by decide)).trans guard⟩

theorem carry (f : Timer x n false true false) (s : Ready x) :
    frame x 5930 166=(frame x 5911 200 && decide (value x=3)) ∧
      frame x 5930 167=true := by
  have g := relay s (entrance f)
  have e : value (frame x 5910)=value x := by
    rw [value,(reset f).1,(reset f).2]
    rfl
  rw [←Ruler.add,e,←(unit f).2.1] at g
  exact g

theorem body (f : Timer x n false true false) (g : Timer y m false true false)
    (eq : ∀ i<201, x i=y i) (i : Int) (hi : i<166) :
    frame x 5930 i=frame y 5930 i := by
  rw [show 5930=5922+8 by decide,Ruler.add x,Ruler.add y]
  apply light_cone
  intro j lo top
  rcases Nat.le_total m n with le|le
  · exact unaltered f g le eq _ (by omega) _ (by omega)
  · exact (unaltered g f le (fun _ hi => (eq _ hi).symm) _ (by omega) _ (by omega)).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
