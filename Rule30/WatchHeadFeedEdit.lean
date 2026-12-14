import Rule30.WatchHeadFeedSeed

/-!
Two intervention experiments. At equal travel lengths the just-written
A,B parities control the outgoing lookup marker. Changing only the
comparison cell later also diverts the marker. The entire chosen
continuation is available in both experiments.
-/
namespace Rule30.HeadFeed
open Ruler
open HeadScale (Input Channel Mouth)
open HeadRates (shift)
open HeadCompare (change replace)
open HeadCascade (nor)

def patch (c : Input) (y : Row) (a b : Bool) :=
  replace (run (seed c y) 1472) (c.source-1) a b

def altered (c : Input) (y : Row) (a b : Bool) :=
  shift (run (patch c y a b) (1+c.gate)) (meeting c)

variable (c : Input) (y : Row) (a b : Bool)

theorem patched : Channel (step (patch c y a b)) c (nor a b) := by
  have z := c.geometry
  have eq (i : Int) (h : c.marker-18≤i) :
      run (seed c y) 1472 i=run c.seed 1472 i :=
    light_cone (fun j l _ => keep c y j (by omega))
  have m : Mouth (run (seed c y) 1472) c.source (c.state.visit 2).bits := by
    constructor
    · rw [eq _ (by omega),c.mouth.guard]
    intro i hi
    rw [eq _ (by omega),c.mouth.group i hi]
  apply HeadScale.prepare (m.edit a b)
  intro i hi
  rw [replace,if_neg (by omega),if_neg (by omega),eq _ (by omega),c.prepared i hi]

theorem response (order : c.low≤c.high) :
    Wall (altered c y a b) c.floor c.k (if c.high=c.low then nor a b else false) y := by
  have p := place c
  have u := c.geometry
  have d : ↑c.gate≤c.source := by
    simp [Input.source,Input.gate,HeadCascade.right,HeadCascade.flight,HeadCascade.base]
    omega
  constructor
  · have h := ((patched c y a b).writer order).1
    change HeadCascade.Gate (run (run (patch c y a b) 1) c.gate) (-17) _ _ at h
    rw [←run_add] at h
    intro i hi
    rw [altered,shift,show c.floor+↑i+↑(meeting c)= -17+↑i by omega]
    exact h i hi
  intro i hi
  have m : (altered c y a b) i=frame (seed c y) (meeting c) i := by
    rw [altered,shift,frame,show meeting c=1472+(1+c.gate) by unfold meeting;omega,
      run_add (seed c y)]
    apply light_cone
    intro k _ hk
    rw [patch,replace,if_neg (by unfold meeting at *;omega),if_neg (by unfold meeting at *;omega)]
  exact m.trans (installed c y _ hi)

theorem reroute (arm : c.k=true) (eq : c.high=c.low) :
    Outlet (frame (altered c y a b) 2485) (outlet c) (nor a b) y := by
  have t := (response c y a b (by omega)).route
  rwa [if_pos eq,arm,show vote true (nor a b)=nor a b from rfl] at t

def switch (c : Input) (y : Row) (q : Bool) :=
  change (frame (seed c y) (meeting c)) c.floor q

theorem divert (order : c.low≤c.high) (arm : c.k=true) (q : Bool) :
    Outlet (frame (switch c y q) 2485) (outlet c) q y := by
  have h := ((meet c y order).switch q).route
  rwa [arm,show vote true q=q from rfl] at h

theorem unchanged (q : Bool) (t : Nat) :
    ∀ i≥c.base, frame (switch c y q) t i=frame (seed c y) (meeting c+t) i := by
  have g := c.geometry
  rw [add]
  apply same
  intro i hi
  rw [switch,change,HeadSplit.put,if_neg (by omega)]

end Rule30.HeadFeed
