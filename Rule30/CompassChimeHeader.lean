import Rule30.CompassChimePair

/-!
A finite header followed by a forward launch phase produces the
whole initial patch on fixed zero periods. The header is recovered
without a radius, rank, or endpoint search.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Ruler (frame)
open Pulse (Word)
open HeadSplit (header)
open Tally (board stored)

def device (data : Word) : Panel := board 0 data

def tick (n : Nat) (data : Word) := (device data).P*phase n+1
def radius (n : Nat) (data : Word) := 2*tick n data+data.length+1

theorem present (n : Nat) (data : Word) :
    (device data).row n=frame (header data.length (Watched.pack data)) (tick n data) := by
  rw [Panel.row,Panel.fromSeed];rfl

theorem edge (n : Nat) (data : Word) :
    let x := (device data).row n
    let l := -2*(tick n data:Int)
    let u := (data.length:Int)+1
    x l=true ∧ x u=true ∧ (∀ j, j<l ∨ u<j → x j=false) := by
  let q := device data
  let t := tick n data
  have s : q.e.site=0 := rfl
  have h : ∀ i>(data.length:Int)+1, q.e.seed i=false := HeadSplit.above _ _
  have a := Pulse.dark h t
  have v : q.e.seed (↑data.length+1)=true := by
    change header data.length (Watched.pack data) _=_
    simp [header]
  have e : q.row n=frame q.e.seed t := present n data
  change q.row n (-2*↑t)=true ∧ q.row n _=true ∧ ∀ j, j< -2*(t:Int) ∨ _ → q.row n j=false
  rw [e]
  refine ⟨?_,a.1.trans v,?_⟩
  · rw [frame,show -2*(t:Int)+t=q.e.site-t by omega]
    exact (q.e.start.after _).1
  intro i z
  rcases z with l|l
  · rw [frame]
    exact (q.e.start.after _).2 _ (by omega)
  exact a.2 _ l

theorem retained (n : Nat) (data : Word) : stored data.length 1 ((device data).row n)=data := by
  let q := device data
  have p : q.e.period=Tally.period data.length := rfl
  have z := q.e.active
  have f : frame (q.row n) (Tally.roll data.length 1)=q.e.phase (2^q.i*phase n+2) := by
    rw [Panel.row,Turn.Panel.stream,←Ruler.add,show q.age q.cap=1 by
      rw [Tally.Board.age,Tally.Board.L];omega]
    rw [Tally.roll,HeadContact.Train.phase_add,←p,Nat.add_sub_of_le (by omega)]
  change stored data.length 1 (q.row n)=data
  apply List.ext_getElem
  · simp [stored]
  intro i hi hj
  simp only [stored,List.getElem_ofFn,f]
  rw [q.e.reset _ _ (by change (0:Int)≤↑i+1;omega)]
  change header data.length (Watched.pack data) (↑i+1)=_
  rw [header,if_neg (by omega),if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

def clocked (k : Nat) (x : Row) := device (stored k 1 x)
def event (k : Nat) (x : Row) := (clocked k x).event x
def returns (k : Nat) (x : Row) := (clocked k x).returns x

theorem recognizes (n : Nat) (data : Word) :
    let q := device data
    let x := q.row n
    clocked data.length x=q ∧
      (∀ t, event data.length x t=decide (t=q.ticks n)) ∧
      (∀ m t, returns data.length x m t ↔ t=q.elapsed n m) := by
  dsimp only [clocked,event,returns]
  rw [retained]
  exact ⟨rfl,(device data).alarm _,(device data).exactReturns _⟩

end Rule30.Rotor.Front.Pair.Compass.Chime
