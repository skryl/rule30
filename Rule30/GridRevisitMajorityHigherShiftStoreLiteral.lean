import Rule30.GridRevisitMajorityHigherShiftStoreHold

/-!
A single bit at offset −17 selects an input to the two-bit
register. The 15-step calculation isolates the remaining tape.
No cells in that tape need to be reloaded for a literal change.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Tape Digit)
open Diagonal.Packets (readAt read_realize realize read_injective)
open LampStop.Borrow (Reads)
open LampStop.Borrow.Plate (word quiet Band band isolate)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

def literal (u : Bool) : Nat := if u then 0x2bb52493 else 0x2bb42493
def field (u : Bool) := LampStop.Borrow.Plate.word 15 (literal u)
def plant (x : Row) (p : Int) (b : Bool) := HiddenTile.Relay.put x (p-17) b
def entry (p : Int) (g : Bool) (f : Tape) : Row := fun i =>
  if i<p then realize f (1-p+i) else if i=p+1 then g else false

theorem seam : ∀a b : Bool,quiet 15 (literal a) (literal b)=true := by decide +kernel
theorem sameBits : ∀(a b : Bool) (i : Fin 30),
    (literal b).testBit i.val=(if i.val=16 then b else (literal a).testBit i.val) := by decide +kernel

variable {x y : Row} {p : Int} {g u : Bool} {f : Tape} {q r : List Digit}

theorem joined (q r : List Digit) (f : Tape) :
    prepend (q++r) f=prepend q (prepend r f) := by
  funext i
  simp only [prepend,List.length_append]
  by_cases l : i<q.length
  · rw [dif_pos (by omega),List.getElem_append_left l,dif_pos l]
  rw [dif_neg l]
  by_cases v : i<q.length+r.length
  · rw [dif_pos v,List.getElem_append_right (by omega),dif_pos (by omega)]
  rw [dif_neg v,dif_neg (by omega),Nat.sub_add_eq]

theorem leftRead (h : ∀i<p,x i=y i) : readAt x (p-1)=readAt y (p-1) := by
  funext i
  rw [readAt,readAt]
  congr 1 <;> apply light_cone <;> intro j _ r <;> exact h j (by omega)

theorem entrance (p : Int) (g : Bool) (f : Tape) :
    readAt (entry p g f) (p-1)=f := by
  have a : ∀i<p,entry p g f i=view (realize f) (1-p) i := by
    intro i l;rw [entry,if_pos l];rfl
  rw [leftRead a]
  funext t
  have e := read_realize f 0 t
  rw [readAt,Int.natCast_zero,Int.mul_zero] at e
  rw [readAt,view_run,view,view,show 1-p+(p-1-↑t-1)=0-↑t-1 by omega,
    show 1-p+(p-1-↑t)=0-↑t by omega]
  exact e

theorem rewriteField (h : Supply x p (field u) f) (b : Bool) :
    Supply (plant x p b) p (field b) f := by
  have a := band (show Reads x (p-1) 0 (LampStop.Borrow.Plate.word 15 (literal u)) from h.first)
  have c : Band (plant x p b) p 15 (literal b) := by
    intro i l
    have z := sameBits u b ⟨i,l⟩
    dsimp only at z
    rw [z,←a i l,LampStop.Borrow.Plate.cell,LampStop.Borrow.Plate.cell,
      plant,HiddenTile.Relay.put]
    split <;> split <;> first | rfl | omega
  have e := isolate a c (fun i l=>by
    rw [LampStop.Borrow.Plate.cell,LampStop.Borrow.Plate.cell,plant,
      HiddenTile.Relay.put,if_neg (by omega)]) (seam u b)
  have d : ∀i<p-↑(15:Nat),run x 15 i=run (plant x p b) 15 i := by
    intro i l
    have z := e (p-↑(15:Nat)-1-i).toNat
    rw [LampStop.Borrow.Plate.cell,LampStop.Borrow.Plate.cell,
      show p-↑(15:Nat)-1-↑(p-↑(15:Nat)-1-i).toNat=i by omega] at z
    exact z
  have y := h.later
  rw [field,LampStop.Borrow.Plate.word_length,leftRead d] at y
  unfold Supply
  funext i
  by_cases l : i<15
  · rw [prepend,dif_pos (by unfold field;simp [l])]
    simpa only [Nat.zero_add] using c.read i (by simp [l])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have z := congrFun y k
  rw [show p-↑(15:Nat)-1=p-1-↑(15:Nat) by omega,LampStop.Borrow.later] at z
  rw [prepend,field,dif_neg (by rw [LampStop.Borrow.Plate.word_length];omega),
    LampStop.Borrow.Plate.word_length,Nat.add_sub_cancel_left,z]

theorem literalPin (p : Int) (g u : Bool) (f : Tape) :
    entry p g (prepend (field u) f) (p-17)=u := by
  have s : Supply (entry p g (prepend (field u) f)) p (field u) f := entrance ..
  have c := band (show Reads _ _ _ (LampStop.Borrow.Plate.word 15 _) from s.first) 16 (by decide)
  rw [LampStop.Borrow.Plate.cell,show p-1-↑(16:Nat)=p-17 by omega] at c
  exact c.trans (by cases u <;> rfl)

theorem literalOnly (p : Int) (g u b : Bool) (f : Tape) :
    entry p g (prepend (field b) f)=plant (entry p g (prepend (field u) f)) p b := by
  have s : Supply (entry p g (prepend (field u) f)) p (field u) f := entrance ..
  funext i
  by_cases l : i<p
  · exact read_injective ((entrance ..).trans (rewriteField s b).symm) i (by omega)
  rw [plant,HiddenTile.Relay.put,if_neg (by omega),entry,entry,if_neg l,if_neg l]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
