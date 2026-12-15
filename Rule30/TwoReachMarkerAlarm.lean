import Rule30.TwoReachMarkerAdaptive

/-!
The finite stationary ending. A single uniform alarm and one
editing site for either mode. The same construction can use an
instruction budget or the operand sum as an effective bound.
-/
namespace Rule30.Two.Reach.Marker.Alarm
open Feedback.Five (State Device packet detector)
open Feedback.Five
open Panel (choose)
open Recurrent (toggle)
open Feedback.Wall (place stripe)

def test := Device.keys [1,5]
def gate (a : Bool) (x y n : Nat) := (choose a x y n).seq test

def program (a v : Bool) (x y n : Nat) := Race.Station.encode (gate a x y n) (pack v true)

def turns (a : Bool) (n : Nat) := 3*position a (index n)+110
def span (a : Bool) (n : Nat) := 2049*turns a n
def date (a : Bool) (n : Nat) := 13*span a n+4
def point (a : Bool) (n : Nat) : Int := 6*(span a n:Int)+7

theorem accepts (s : State) :
    test.action s=0 ↔ (packet s).testBit 7=true ∧ (packet s).testBit 4=true := by
  decide +revert +kernel

theorem result (a v : Bool) (x y n : Nat) :
    (gate a x y n).action (pack v true)=0 ↔
      stopped Source.table (Source.runPairs (Source.start v x y) n) := by
  rw [gate,Device.apply_seq,choose,Panel.action,Marker.action,accepts,Source.halt]
  obtain ⟨h,g⟩ := Marker.physical v x y n
  rw [←h]
  exact and_congr_right (fun h => by rw [g h])

theorem length (a : Bool) (x y n : Nat) : (gate a x y n).turns=turns a n := by
  rw [gate,Device.turns,Device.cost_seq,choose,Panel.length,show test.cost=4 by rfl,turns]

theorem size (a : Bool) (x y n : Nat) : Race.Station.size (gate a x y n)=span a n := by
  rw [Race.Station.size,Device.delay,length,span];omega

theorem pulse (a v : Bool) (x y n t : Nat) :
    detector.fires (run ((program a v x y n).row []) t) ↔
      t=date a n ∧ stopped Source.table (Source.runPairs (Source.start v x y) n) := by
  rw [program,Race.Station.built,Device.pulse,Device.date,result,date,
    ←Race.Station.size,size]

theorem bounded (a v : Bool) (x y n t : Nat) :
    detector.fires (run ((program a v x y n).row []) t) ↔
      t=date a n ∧ ∃ i, i≤2*n ∧
        stopped Source.table (Pair.source Source.table (Source.start v x y) i) := by
  rw [pulse,Pair.source,←Paths.by_horizon];rfl

theorem answer (v : Bool) (x y : Nat) :
    Halts (step Source.table) (stopped Source.table) (Source.start v x y) ↔
      verdict v x y=true := by
  constructor
  · rintro ⟨i,h⟩
    have g : stopped Source.table (Source.runPairs (Source.start v x y) i) :=
      (Paths.by_horizon _ _ _).mpr ⟨i,by omega,h⟩
    exact ((Source.halt _ _ _ _).mp g).2
  intro h
  exact ⟨2*(x+y+1),(Source.halt _ _ _ _).mpr ⟨decide_eq_true (by unfold limit;split <;> omega),h⟩⟩

theorem complete (a v : Bool) (x y t : Nat) :
    detector.fires (run ((program a v x y (x+y+1)).row []) t) ↔
      t=date a (x+y+1) ∧ Halts (step Source.table) (stopped Source.table) (Source.start v x y) := by
  rw [pulse,Source.halt,answer,ready,decide_eq_true_eq,and_iff_right (show limit v x y<x+y+1 by unfold limit;split <;> omega)]

def seed (a v : Bool) (x y n : Nat) := High.Finish.slot (gate a x y n) (pack v true)
  (Seal.tape (Recurrent.Line.clock (2048*turns a n) stripe))

theorem data (a v : Bool) (x y n : Nat) (j : Int) :
    (program a v x y n).row [] j=seed a v x y n (j-6*span a n) := by
  rw [program,Race.Station.built,Device.board,Device.placed,place,Device.delay,length]
  rw [show turns a n+2048*turns a n=span a n by unfold span;omega]
  rfl

theorem independent (v : Bool) (n : Nat) (j : Int) :
    Independent (fun x y => (program true v x y n).row [] j) := by
  let i := j-6*(span true n:Int)
  by_cases e : i<0
  · have u (x y : Nat) := Panel.isolated (stream x y) (index n) (pack v true) test
      (Seal.tape (Recurrent.Line.clock (2048*turns true n) stripe)) i e
    simp only [data,seed,gate,choose,←show i=j-6*(span true n:Int) by rfl,u,Serial.tape]
    rcases stream_independent (Serial.index i) with h|h
    · left
      intro x y z
      dsimp only at h ⊢
      rw [h x y z]
    right
    intro y x z
    dsimp only at h ⊢
    rw [h y x z]
  left
  intro x y z
  unfold i at e
  simp only [data,seed,High.Finish.slot,if_neg e]

theorem switched (a v : Bool) (x y n : Nat) :
    toggle ((program a v x y n).row []) (point a n)=(program a (!v) x y n).row [] := by
  funext j
  by_cases e : j=point a n
  · subst j
    rw [toggle,if_pos rfl,data,data,point,
      show 6*(span a n:Int)+7-6*span a n=7 by omega]
    cases v <;> rfl
  rw [toggle,if_neg e,data,data,seed,seed,High.Finish.slot,High.Finish.slot]
  split
  · rfl
  split
  · have z (p : Fin 8) (b : p.val≠7) :
        (packet (pack v true)).testBit p.val=(packet (pack (!v) true)).testBit p.val := by
      decide +revert +kernel
    unfold point at e
    exact z ⟨(j-6*span a n).toNat,by omega⟩ (by simp only;omega)
  rfl

end Rule30.Two.Reach.Marker.Alarm
