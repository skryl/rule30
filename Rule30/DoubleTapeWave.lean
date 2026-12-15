import Rule30.DoubleTapeRhythmLanes
import Rule30.DoubleTapeCascadePanel

/-! An indefinitely repeated zero digit leaves one of exactly two
moving 16-bit words after three stages. Its value depends only on
the raw incoming command. All other higher cells are unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Direction.Cascade (Digit Stage Train)
open Rhythm.Lanes
open Rule30.Plan.Packed (join join_left join_right ones_bit)
open Center (word_bit)
open Center.Reverse (short)
set_option Elab.async false

def Tail (x : Row) (j : Int) := ∀ k, Train x j (List.replicate k 0)
def mode (q : Bool) : Nat := if q then 0x05ff else 0x5722

private def lift (z : Nat) :=
  block (Rhythm.Lanes.advance (join 2048 16 (solid 4882 16) z) 8) 0 16

private def seed (q : Bool) (v : Nat) :=
  join 2048 5 (solid ((q.toNat+2) ||| (v <<< 2)) 5) (Rhythm.Lanes.upper 11)

set_option maxHeartbeats 3000000 in
private theorem table (q : Bool) (v : Fin 8) :
    lift (lift (lift (seed q v.val)))=solid (mode q) 16 := by
  decide +revert +kernel

variable {x : Row} {j : Int} {m z : Nat}

private theorem lane {i n : Nat} (hm : m<2048) (hi : i<n) (hn : n≤11) :
    Rule30.Plan.Packed.bit 2048 (Rhythm.Lanes.upper n) i m=m.testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Rhythm.Lanes.upper]
    by_cases lt : i<n
    · rw [join_left hm lt]
      exact ih lt (by omega)
    rw [show i=n by omega,join_right (by omega),Nat.sub_self,Rule30.Plan.Packed.bit,Nat.mul_zero,Nat.zero_add,
      Nat.testBit_xor,Center.Masks.zeroes_bit (by omega) hm,ones_bit,decide_eq_true hm]
    cases m.testBit n <;> rfl

private theorem enter (guard : x (j+1)=true) :
    ∃ v : Fin 8, ∃ m<2048, View x j m (seed (x j) v.val) 16 := by
  let v := Center.Reverse.word x (j+2) 3
  let m := Center.Reverse.word x (j+5) 11
  have hv : v<8 := short ..
  have hm : m<2048 := short ..
  have head : Fits x j 2 ((x j).toNat+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      cases x j <;> decide
    rw [show j+↑(1:Nat)=j+1 by omega,guard]
    cases x j <;> decide
  have low : Fits x (j+2) 3 v := fun _ hi => (word_bit _ _ hi).symm
  have first := head.join low (by cases x j <;> decide)
  refine ⟨⟨v,hv⟩,m,hm,?_⟩
  intro i hi
  rw [seed]
  by_cases lt : i<5
  · rw [join_left hm lt,solid_bit hm lt]
    exact (first i lt).symm
  rw [join_right (by omega),lane hm (by omega) (by decide),
    show j+i=j+5+↑(i-5:Nat) by omega]
  exact word_bit _ _ (by omega)

private theorem step (h : Stage x (j-16) 0) (hm : m<2048) (e : View x j m z 16) :
    View (frame x 8) (j-16) m (lift z) 16 := by
  have init : View x (j-16) m (join 2048 16 (solid 4882 16) z) 32 := by
    intro i hi
    by_cases low : i<16
    · rw [join_left hm low,solid_bit hm low]
      exact (h.1 i low).symm
    rw [join_right (by omega),e _ (by omega),show j-16+i=j+↑(i-16:Nat) by omega]
  have out := init.after (t:=8) (n:=16)
  intro i hi
  rw [lift,block_bit hm hi,Nat.zero_add,out i hi,frame,
    show j-16+↑(8:Nat)+i=j-16+i+↑(8:Nat) by omega]

theorem Tail.head (h : Tail x j) : Stage x (j-16) 0 := (h 1).1

theorem Tail.next (h : Tail x j) : Tail (frame x 8) (j-16) := by
  intro k
  have a := h (k+1)
  rw [List.replicate_succ,Train] at a
  exact a.2

theorem Tail.shift (h : Tail x j) (k : Nat) :
    Tail (frame x (8*k)) (j-16*k) ∧ frame x (8*k) (j-16*k)=x j := by
  induction k with
  | zero => simpa [Ruler.origin] using h
  | succ k ih =>
    obtain ⟨g,e⟩ := ih
    rw [Nat.mul_succ,Ruler.add,show j-16*↑(k+1:Nat)=j-16*k-16 by omega]
    have a := g.head.run.2.1
    rw [Int.sub_add_cancel,e] at a
    exact ⟨g.next,a.trans (by cases x j <;> decide)⟩

theorem Tail.force (h : Tail x j) (b : Bool) : Tail (Direction.Cascade.force x j b) j :=
  fun k => (h k).force b

theorem Tail.three (h : Tail x j) : Fits (frame x 24) (j-48) 16 (mode (x j)) := by
  have guard := h.head.2
  rw [show j-16+17=j+1 by omega] at guard
  obtain ⟨v,m,hm,input⟩ := enter guard
  have z := step h.next.next.head hm (step h.next.head hm (step h.head hm input))
  rw [←Ruler.add,←Ruler.add,table,show j-16-16-16=j-48 by omega] at z
  intro i hi
  exact (z i hi).symm.trans (solid_bit hm hi)

theorem Tail.steady (h : Tail x j) (k : Nat) (lo : 3≤k) :
    Fits (frame x (8*k)) (j-16*k) 16 (mode (x j)) := by
  obtain ⟨g,e⟩ := h.shift (k-3)
  have a := g.three
  rw [←Ruler.add,e,show 8*(k-3)+24=8*k by omega,
    show j-16*↑(k-3:Nat)-48=j-16*k by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
