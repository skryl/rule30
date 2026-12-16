import Rule30.HiddenTileHollyApexBankRun

/-! One unconditional low applied to a single cell on the return
path turns one complement into a controlled write. This is an
intervention experiment. The ordinary shift needs no edits. -/
namespace Rule30.TagRelay.Apex.Bank
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
open Repeater.Clear (erase silence)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def edited (x : Row) := erase (run x 34977) 175
def write (x : Row) := run (edited x) 407
def result (v : Nibble) := (!a v) && (b v || !(c v && d v))
def update (v : Nibble) := push v (result v)
def arriving (v : Nibble) :=
  Rule30.TagRelay.Sixteen.Switch.eval script (Cross.arrive (phase v))

variable {x y : Row} {v : Nibble}

theorem oneCell (x : Row) (j : Int) : edited x j≠run x 34977 j ↔
    j=175 ∧ run x 34977 j=true := by
  by_cases h : j=175 <;> simp [edited,erase,h]

theorem entry (g : Ready x (issue y) (phase v)) :
    Four.Store (view (run x 34941) 170) (Lift.supply y) (arriving v) := by
  have r := Cross.arrived (n:=2797)
    (y:=Rule30.TagRelay.Sixteen.Switch.issue script (Lift.supply y)) g (by decide)
  have m := Rule30.TagRelay.Sixteen.Switch.execute script r
  have e : view (run (view (run x (3581+10*2797)) (↑(2797:Nat)-1229))
      (Rule30.TagRelay.Sixteen.Switch.ticks script))
      (-↑(Rule30.TagRelay.Sixteen.Switch.distance script))=view (run x 34941) 170 := by
    funext k
    rw [Fir.view_run,←run_add,view,view,view]
    change run x (31551+3390) (↑(2797:Nat)-1229+(-↑(1398:Nat)+k))=_
    congr 1 <;> omega
  rw [e] at m
  exact m

theorem selected (v : Nibble) : silence (Lift.arrive (arriving v))=phase (update v) := by
  change silence (Bridge.station script (phase v))=_
  rw [action]
  exact (by decide +kernel : ∀i : Nibble,silence (phase (rotate i))=phase (update i)) _

theorem effect (v : Nibble) :
    b v=a (update v) ∧ c v=b (update v) ∧ d v=c (update v) ∧ d (update v)=result v ∧
    (rotate v≠update v ↔ v=12) := by decide +revert +kernel

theorem live (g : Stores x 12) : run x 34977 175=true := by
  have r := Repeater.Clear.sample (entry (ready g))
  rw [Fir.view_run,view,←run_add] at r
  exact r.trans (by decide +kernel)

theorem writes (g : Ready x (issue y) (phase v)) : Ready (write x) y (phase (update v)) := by
  have r := Repeater.Clear.landed (entry g)
  have e : erase (run (view (run x 34941) 170) 36) 5=view (edited x) 170 := by
    funext k
    rw [erase,Fir.view_run,view,view,edited,erase,←run_add]
    simp only [show (170:Int)+k=175 ↔ k=5 by omega]
  have z : view (run (view (edited x) 170) 407) (-170)=write x := by
    funext k
    rw [Fir.view_run,view,view,write]
    congr 1;omega
  rwa [e,z,selected] at r

theorem continuation (g : Stores x v) (k : Nat) :
    Stores (run (write x) (period*k)) (turn (update v) k) ∧
    Cells (run (write x) (period*k+663)) (turn (update v) k) :=
  ⟨visit (writes (ready g)) k,measured (writes (ready g)) k⟩

theorem fed (g : Stores x v) :
    run (write x) 663 (-365)=result v ∧
    run (write x) (period*3+663) (-518)=result v := by
  have u := (effect v).2.2.2.1
  exact ⟨(read (ready (writes (ready g)))).2.2.2.1.trans u,
    (continuation g 3).2.1.trans ((round _).2.2.1.trans u)⟩

theorem nand (p q : Bool) (g : Stores x (label false false p q)) :
    Cells (run (write x) 663) (label false p q (!(p && q))) ∧
    run (write x) (period*3+663) (-518)=(!(p && q)) := by
  have f := read (ready (writes (ready g)))
  have h := (fed g).2
  rw [show update (label false false p q)=label false p q (!(p && q))
    by cases p <;> cases q <;> rfl] at f
  exact ⟨f,h.trans (by cases p <;> cases q <;> rfl)⟩

end Rule30.TagRelay.Apex.Bank
