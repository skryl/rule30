import Rule30.LampStopBorrowToggleContactOctetTurn

/-!
A site generated in the rolling instruction cycle switches a later
accumulator update from decrement to increment. This effect is
available again on each lap, with no change to the clock or the
initial NOR. The ordinary orbit needs no interventions.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
open Ruler (frame)
open Packet (Has)
open HiddenTile.Relay (put)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9100

def edited (z : Row) (i : Nat) : Row :=
  let f := Rule30.run z (Turn.tick 1 i)
  put f (Turn.siteAt i) (!f (Turn.siteAt i))

theorem split (b d : Bool) (q : Data) (s : Acc) (i k : Nat) :
    go b d q s (i+k)=go b d (go b d q s i).1 (go b d q s i).2 k := by
  induction k with
  | zero => simp [go]
  | succ k ih => rw [←Nat.add_assoc,go,ih,go]

private theorem changed : ∀b d : Bool,∀q : Data,∀s : Acc,∀i : Fin 7,
    (output b d (q+4) s).testBit i.val=
      (if i.val=2 then !(output b d q s).testBit i.val else
        (output b d q s).testBit i.val) := by decide +kernel

variable {x y a v b d : Bool} {z : Row} {j : Int} {q : Data} {s : Acc} {n k i : Nat}

theorem highEdit (w : Has z (j-199) 7 (output b d q s)) :
    Has (toggle z j 4) (j-199) 7 (output b d (q+4) s) := by
  intro r e
  have g := changed b d q s ⟨r,e⟩
  dsimp only at g
  rw [g,w r e,toggle,put,cell,show (4:Slot).val=4 by rfl]
  split
  · rename_i c
    have t : j-199+↑r=j-193-↑(4:Nat) := by omega
    rw [t,if_pos rfl]
  rw [if_neg (by omega)]

theorem contact (w : Row) (n : Nat) (v x y : Bool) (l : i<n) :
    let f := frame (Turn.board w n v x y) (Turn.tick 1 i)
    let a := Turn.result x y
    let p := sequence x y a i
    Clocked f 201 (n-i) v ∧ Has f 2 7 (output (!x) (!a) p.1 p.2) := by
  obtain ⟨h,p⟩ := (Turn.input w n v x y).ready
  have c := (install (b:=!x) (d:=!(Turn.result x y))
    (q:=Turn.register x y (Turn.result x y)) h p).stable (Nat.le_of_lt l)
  rw [←Ruler.add,←Ruler.add,←Ruler.add,
    show 1+(12+(144+12288*i))=Turn.tick 1 i by unfold Turn.tick;omega] at c
  refine ⟨c,?_⟩
  have g := (actual w n v x y).visits i (Nat.le_of_lt l)
  simp only [expected,Turn.signal,Stride.output,decide_eq_false (Nat.ne_of_lt l),
    Bool.false_and,Bool.xor_false] at g
  intro r e
  rw [frame,show 2+(↑r:Int)+↑(Turn.tick 1 i)=first i+↑r by
    unfold Turn.tick first Turn.siteAt;omega]
  exact g r e

private theorem shift (z : Row) (i : Nat) :
    toggle (frame z (Turn.tick 1 i)) 201 4=view (edited z i) (Turn.tick 1 i) := by
  funext r
  rw [toggle,put,view,edited,put,cell,show (4:Slot).val=4 by rfl]
  split
  · rw [if_pos (by unfold Turn.tick Turn.siteAt;omega),frame,
      show (201:Int)-193-↑(4:Nat)+↑(Turn.tick 1 i)=Turn.siteAt i by
        unfold Turn.tick Turn.siteAt;omega]
  rw [if_neg (by unfold Turn.tick Turn.siteAt;omega),frame,Int.add_comm r]

theorem reprogram (w : Row) (n : Nat) (v x y : Bool) (l : i<n) (e : i+k≤n) :
    let a := Turn.result x y
    let p := sequence x y a i
    let r := go (!x) (!a) (p.1+4) p.2 k
    Has (Rule30.run (edited (Turn.board w n v x y) i) (12288*k)) (first (i+k)) 7
      (output (Turn.signal x v n (i+k)) (!a) r.1 r.2) := by
  obtain ⟨h,p⟩ := contact w n v x y l
  have a := live (h.flip 4) (highEdit (j:=201) p) (by omega) (k:=k) (by omega)
  rw [shift,focus,show decide (k=n-i)=decide (i+k=n) by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega] at a
  dsimp only
  intro r u
  have t := a r u
  rw [view,frame,show ↑(Turn.tick 1 i)+(201-199+↑r)+↑(12288*k)=
    first (i+k)+↑r by unfold Turn.tick first Turn.siteAt;omega] at t
  exact t

theorem lap (k : Nat) : sequence false false true (8*k)=(6,0) := by
  change go true false 6 0 (8*k)=(6,0)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,split,ih]
    decide

theorem change (w : Row) (n : Nat) (v : Bool) (l : 8*k+2≤n) :
    let z := Turn.board w n v false false
    let b := Turn.signal false v n (8*k+2)
    let i := 8*k+1
    Has (Rule30.run z (Turn.tick 1 i)) (first i) 7 (output true false 7 3) ∧
    command true false 7=.dec ∧ command true false (7+4)=.inc ∧
    Has (Rule30.run z (Turn.tick 1 (i+1))) (first (i+1)) 7 (output b false 0 2) ∧
    Has (Rule30.run (edited z i) 12288) (first (i+1)) 7 (output b false 4 0) := by
  have p : sequence false false true (8*k+1)=(7,3) := by
    have g := lap k
    unfold sequence at g ⊢
    rw [go,g]
    decide
  have q : sequence false false true (8*k+2)=(0,2) := by
    unfold sequence at p ⊢
    rw [show 8*k+2=(8*k+1)+1 by omega,go,p]
    decide
  have h := actual w n v false false
  have a := h.visits (8*k+1) (by omega)
  have d := h.visits (8*k+2) l
  have f := reprogram w n v false false (i:=8*k+1) (k:=1) (by omega) (by omega)
  dsimp only at f ⊢
  rw [expected,show Turn.result false false=true by rfl,p,
    show Turn.signal false v n (8*k+1)=true by
      rw [Turn.signal,decide_eq_false (by omega : 8*k+1≠n)];rfl] at a
  rw [expected,show Turn.result false false=true by rfl,q] at d
  rw [show Turn.result false false=true by rfl,p,show 12288*1=12288 by rfl] at f
  exact ⟨a,rfl,rfl,d,f⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
