import Rule30.CompassQueueFlareSpoolSource

/-! Each pair uses two contacts on a moving station. The first tap is at offset 21, the second at offset 10. Station zero is also the stationary receiver for the very last generated symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

def entry (r : Nat) := 7+572*r
def start (r : Nat) := 11+572*r
def point (q : Nat) : Int := 21+286*↑q
def line0 (f : Nat → Row) (t : Nat) := f t 2
def brief (f : Nat → Row) (r : Nat) := f (start r) 9
def early (f : Nat → Row) (r q : Nat) := f (start r) (point q) && !(brief f r)
def late (f : Nat → Row) (r q : Nat) := !(f (testAt r) (line q)) && !(brief f r)
def Reads (f : Nat → Row) (r q : Nat) (b : Bool) :=
  early f r q=b ∧ late f r q=b ∧ late f r 0=(b && decide (q=0))

def travels (f : Nat → Row) (r q : Nat) :=
  Cut.PulseAt (slide (f (entry r)) (13+286*↑q)) 9 true

def lower (f : Nat → Row) (r q : Nat) := mark (f (arrive r)) q

variable {f : Nat → Row} {k r q : Nat}

theorem travels.read (h : travels f r q) :
    run (f (entry r)) 4 (point q)=true ∧ run (f (entry r)) 4 9=false := by
  have p := Cut.contact h
  have v := Cut.read p true
  rw [show Cut.lag true=4 by decide,show Cut.pin true=8 by decide,slideRun,slide,
    show 8+(13+286*(q:Int))=point q by unfold point;omega] at v
  have g := Cut.baseRun (Cut.openWest p) 4 (9-(13+286*↑q)) (by omega)
  rw [slideRun,slide,Int.sub_add_cancel] at g
  refine ⟨v,?_⟩
  rw [g,same (j:=47) (by omega)];decide

theorem lower.read (h : lower f r q) :
    run (f (arrive r)) 2 (line q)=false ∧
      run (f (arrive r)) 2 (line 0)=decide (q≠0) := by
  have p := Cut.contact h
  have v := Drift.Scan.Switch.low h
  refine ⟨v,?_⟩
  by_cases e : q=0
  · subst q;exact v
  have g := Cut.baseRun (Cut.openWest p) 2 (line 0-286*↑q)
    (by unfold line;omega)
  rw [field,slideRun,slide,Int.sub_add_cancel] at g
  rw [g,decide_eq_true e,same (j:=126) (by unfold line;omega)]
  decide

theorem carrier (a : travels f r q) (b : lower f r q)
    (u : run (f (entry r)) 4=f (start r))
    (v : run (f (arrive r)) 2=f (testAt r)) : Reads f r q true := by
  obtain ⟨g,h⟩ := a.read
  obtain ⟨c,d⟩ := b.read
  rw [u] at g h
  rw [v] at c d
  simp [Reads,early,late,brief,g,h,c,d]

theorem first_packet {x : Row} (h : Cut.PulseAt x (Mill.base k) false) (l : 0<r) (u : r≤k) :
    Cut.PulseAt (slide (run x (26*(22*r-1))) (13+286*↑(k-r:Nat))) 9 true := by
  have v := h.flight (22*r-1)
  rw [show Mill.base k-13*↑(22*r-1:Nat)=9+(13+286*↑(k-r:Nat)) by unfold Mill.base;omega,
    decide_eq_true (by omega : (22*r-1)%2=1),Bool.false_xor] at v
  rw [Cut.PulseAt,slideWord]
  refine ⟨?_,v.2⟩
  intro i p
  rw [slide,v.1 _ (by omega)];congr 1;omega

theorem approach (l : 0<r) (u : r≤k) : travels (run (yes k)) r (k-r) := by
  have a := (Mill.Socket.ready k).opened.send
    (z:=false) (a:=true) (b:=false) (c:=false) rfl
  rw [Mill.Socket.change,if_neg (by decide),←run_add] at a
  have e := first_packet a l u
  rw [←run_add,show 15+18+26*(22*r-1)=entry r by unfold entry;omega] at e
  exact e

theorem positive (l : 0<r) (u : r≤k) : Reads (run (yes k)) r (k-r) true := by
  apply carrier (approach l u) (Drift.Scan.Switch.packet u)
  · rw [←run_add,show entry r+4=start r by unfold entry start;omega]
  rw [←run_add,←Drift.Scan.Switch.separation]

theorem negative (r q : Nat) : Reads (run bare) r q false := by
  have p (d : Nat) : run bare (testAt r) (line d)=true := by
    rw [Mill.Socket.orbit,same (j:=126) (by unfold testAt line;omega)]
    decide
  have b : run bare (start r) (point q)=false := by
    rw [Mill.Socket.orbit,same (j:=59) (by unfold start point;omega)]
    decide
  simp [Reads,early,late,b,p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool
