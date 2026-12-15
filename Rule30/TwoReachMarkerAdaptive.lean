import Rule30.TwoReachMarkerPanel

/-!
Drive a timing branch from the observed comparison. The width
and continuation are fixed before loading the operands. The
separated layout keeps every initial cell independent of one
operand, including cells used by the continuation.
-/
namespace Rule30.Two.Reach.Marker.Engine
open Feedback.Five (Device State packet)
open Feedback.Five
open Feedback.Five.Adaptive (Card)
open High.Finish (Timed Ready send lane boundL crop gap lag width)
open Panel (choose)

def takeBit := OutPort.drive (fun s => (packet s).testBit 4)
def port (d : Device) := d.seq takeBit

def setup (d : Device) (v : Bool) (k : Nat) (ds : List Card) :=
  crop (boundL (port d) k ds)
    (High.Finish.slot (port d) (pack v true) (OutPort.shield (lane k ds)))

theorem length (d : Device) : (port d).cost=d.cost+10 := by
  rw [port,Device.cost_seq,takeBit,OutPort.drive,Device.cost_map]

theorem blank (d : Device) (v : Bool) (k : Nat) (ds : List Card) (i : Int)
    (h : i< -(boundL (port d) k ds:Int) ∨ 8≤i) : setup d v k ds i=false := by
  rw [setup,crop]
  split
  · rw [High.Finish.slot,if_neg (by omega),if_neg (by omega)]
  rfl

theorem control (d : Device) (v : Bool) (k : Nat) (ds : List Card) :
    Recurrent.toggle (setup d v k ds) 7=setup d (!v) k ds := by
  funext j
  by_cases e : j=7
  · subst j
    rw [Recurrent.toggle,if_pos rfl,setup,setup,crop,crop,if_pos (by omega),if_pos (by omega)]
    cases v <;> rfl
  rw [Recurrent.toggle,if_neg e,setup,setup,crop,crop]
  split
  · rw [High.Finish.slot,High.Finish.slot]
    split
    · rfl
    split
    · have z (p : Fin 8) (b : p.val≠7) :
          (packet (pack v true)).testBit p.val=(packet (pack (!v) true)).testBit p.val := by
        decide +revert +kernel
      exact z ⟨j.toNat,by omega⟩ (by simp only;omega)
    rfl
  rfl

theorem drives (d : Device) (v u b : Bool) (k : Nat) (ds : List Card)
    (h : d.action (pack v true)=pack u b) :
    Timed k ds b (send (setup d v k ds) (port d)) := by
  have p : (port d).action (pack v true)=OutPort.encode b := by
    rw [port,Device.apply_seq,h,takeBit,OutPort.drive,Device.apply_map,(sites _ _).2]
  exact High.Finish.truncated (High.Finish.ready (High.Finish.loaded _ _ _) p)
    (fun _ hi => if_pos hi)

def row (a v : Bool) (x y n k : Nat) (ds : List Card) :=
  setup (choose a x y n) v k ds

theorem length_choice (a : Bool) (x y n : Nat) :
    (port (choose a x y n)).cost=3*position a (index n)+10 := by
  rw [length,choose,Panel.length]

theorem independent (v : Bool) (n k : Nat) (ds : List Card) (j : Int) :
    Independent (fun x y => row true v x y n k ds j) := by
  have e (x y : Nat) :
      row true v x y n k ds j=
      if -↑(19*(3*position true (index n)+10)+High.Finish.extent k ds:Nat)≤j then
        if j<0 then
          if j< -57*(Serial.position (index n):Int) then
            Feedback.Five.load (List.replicate (Serial.position (index n)) false)
              (Feedback.Control.Dense.load takeBit.tape (OutPort.shield (lane k ds))) j
          else board true v x y j
        else if j<8 then (packet (pack v true)).testBit j.toNat else false
      else false := by
    rw [row,setup,crop,boundL,length_choice]
    split
    · split
      next h =>
        rw [choose,port,Panel.isolated _ _ _ _ _ _ h,board,Marker.input,
          if_pos rfl,Serial.start,if_pos h]
      next h => rw [High.Finish.slot,if_neg h]
    rfl
  rcases Marker.independent v j with h|h
  · left
    intro x y z
    dsimp only at h ⊢
    rw [e,e,h x y z]
  right
  intro y x z
  dsimp only at h ⊢
  rw [e,e,h y x z]

theorem timed (a v : Bool) {x y n : Nat} (p : x<n) (q : y<n) (k : Nat) (ds : List Card) :
    Timed k ds (verdict v x y) (send (row a v x y n k ds) (port (choose a x y n))) :=
  drives _ _ _ _ _ _ (Panel.select _ p q _)

theorem steer (a v : Bool) {x y n : Nat} (p : x<n) (q : y<n) (k : Nat) (ds : List Card) :
    let z := row a v x y n k ds
    let c := port (choose a x y n)
    Timed k ds (verdict v x y) (send z c) ∧
    Timed k ds (!verdict v x y) (send (Recurrent.toggle z 7) c) := by
  refine ⟨timed a v p q k ds,?_⟩
  rw [row,control,show (!verdict v x y)=verdict (!v) x y by
    unfold verdict;cases v <;> cases decide (y<x) <;> rfl]
  exact timed a (!v) p q _ _

def series (a : Bool) (f : Series.Tape) (j : Nat) :=
  Panel.panel a (Series.input f) (Series.boundary f j)

theorem after_jobs (a v : Bool) (f : Series.Tape) (j k : Nat) (ds : List Card) :
    let d := series a f j
    Timed k ds (Series.mode f v j) (send (setup d v k ds) (port d)) := by
  have e : (series a f j).action (pack v true)=pack true (Series.mode f v j) := by
    rw [series,Panel.action,Series.exact_head,Series.handoff]
  exact drives _ _ _ _ _ _ e

end Rule30.Two.Reach.Marker.Engine
