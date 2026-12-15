import Rule30.CompassQueueFlareSwitchOutput

/-! Both positive openings occur at actual Queue commands. The raw
table reader recovers the unique wait. The key uses only the bit at
the corresponding changed ray, with no external read after setup. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Pulse (Word)
open CTS (next)
open Relay (tape after copies)
open Fast (Clock)
open Ruler (frame)

def small (w : Word) := clock 98 68 w
def large (m : Nat) (b : Bool) := clock 6 (index (depth m)) (after m b)

private theorem registered {u n : Nat} {w v : Word}
    (e : launch 0 w+u=launch 3 (true::v))
    (a : run (board (2*u) n w) (2*u) (Key.tap n)=false) :
    let c := clock (2*u) n w
    Key.Aligned c u 3 ∧ c.Mark 3 1 (c.row u) ∧ c.parse (c.row u) 3 (true::v)=true := by
  let c := clock (2*u) n w
  have l : c.E+u=launch 3 (true::v) := e
  have r : c.tap (3+1)+↑(c.P*u:Nat)=Key.tap n := by
    rw [show c.tap (3+1)=top (2*u) n from tap ..,top,show c.P=2 from rfl,Int.sub_add_cancel]
  have y : c.row u (c.tap (3+1))=false := by
    rw [Clock.row,frame,r];exact a
  have k := (Key.head l).mpr rfl
  have p : Key.polarity c 3=false := k.symm.trans y
  have f := (c.parsed l 3 (true::v)).mpr ⟨rfl,rfl⟩
  refine ⟨⟨n,r.symm,?_⟩,⟨3,v,rfl,f⟩,f⟩
  change Key.Open (run c.x (c.P*u)) n (Key.polarity c 3)
  rw [p]
  exact opening ..

theorem command (b : Bool) :
    let c := small [b]
    let t := if b then 49 else 3
    (∀ u, c.RawMove [1,0,2] (c.row 0) u ↔ u=t) ∧
    c.State (next (start [b])) t := by
  let c := small [b]
  let t := if b then 49 else 3
  have e : c.E+0=launch 0 [b] := rfl
  have h : c.Loaded program := loaded ..
  have g (u : Nat) : c.RawMove [1,0,2] (c.row 0) u ↔ u=t := by
    rw [show [1,0,2]=Fast.shape program from rfl,c.rawMove h e]
    cases b <;> rfl
  exact ⟨g,by simpa only [Nat.zero_add] using ((c.rawTransition h (c.start (w:=[b]) rfl)).2 t ((g _).mpr rfl)).2⟩

theorem appended :
    let c := small [true]
    Key.Aligned c 49 3 ∧ c.Mark 3 1 (c.row 49) ∧ c.parse (c.row 49) 3 [true]=true := by
  apply registered (u:=49) (w:=[true]) (v:=[]) (n:=68) rfl
  rw [sample];decide +kernel

theorem promoted (m : Nat) :
    let c := large m true
    Key.Aligned c 3 3 ∧ c.Mark 3 1 (c.row 3) ∧ c.parse (c.row 3) 3 (copies (m+1))=true := by
  have e : launch 0 (after m true)+3=launch 3 (copies (m+1)) := pop 0 false _
  have a := (surface m true).2
  rw [run_add,row] at a
  exact registered (u:=3) (n:=index (depth m)) (w:=after m true)
    (v:=false::true::copies m) e a

theorem largeCommand (m : Nat) :
    let c := large m true
    (∀ u, c.RawMove [1,0,2] (c.row 0) u ↔ u=3) ∧
    c.State (next (start (after m true))) 3 := by
  let c := large m true
  have h : c.Loaded program := loaded ..
  have e : c.E+0=launch 0 (false::copies (m+1)) := rfl
  have g (u : Nat) : c.RawMove [1,0,2] (c.row 0) u ↔ u=3 := by
    rw [show [1,0,2]=Fast.shape program from rfl,c.rawMove h e]
    simp [cost,production,skip,body]
  exact ⟨g,((c.rawTransition h (c.start (w:=after m true) rfl)).2 3 ((g _).mpr rfl)).2⟩

theorem physical :
    let x := code.row [true]
    run x 97 912=true ∧ run x 98 913=false ∧ first x 1921 ∧
    ¬rings (Copy.flip (run x 98) 913) := by
  refine ⟨?_,?_,hit,fun h => ((short [true] (by decide)).2.mp h) rfl⟩
  · rw [direct _ (by decide),show (912:Int)=top 98 68+↑(97:Nat) by decide,value]
    decide +kernel
  have g := (immediate [true] (by decide)).2
  rw [show (!decide ([true]=[true]))=false by decide] at g
  exact g

theorem rowAt (m : Nat) (b : Bool) (n : Nat) (i : Int) :
    (large m b).row n i=run (code.row (tape m b)) (depth m+2*n) (i+↑(2*n:Nat)) := by
  rw [run_add,row]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
