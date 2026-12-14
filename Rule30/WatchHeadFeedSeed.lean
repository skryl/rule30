import Rule30.WatchHeadFeed

/-!
The upper half-line contains the four running amounts, their marks,
and a comparison receiver. Install an arbitrary lower computation at
the output of that receiver. The compiler has no lookup result input.
-/
namespace Rule30.HeadFeed
open Ruler
open HeadScale (Input Channel Panel decode radius start seat)
open HeadRates (tick shift)
open HeadCascade (Gate)
open Quad.Glider.Courier (Below rewind rewind_high rewind_low)

def meeting (c : Input) := 1473+c.gate
def arrival (c : Input) := meeting c+2485
def outlet (c : Input) := c.floor-3249
def seed (c : Input) (y : Row) :=
  rewind c.seed (cache c.floor c.k y) c.floor (meeting c)

variable (c : Input) (y : Row)

theorem place :
    c.floor+↑(meeting c)= -17 ∧ outlet c+↑(arrival c)= -781 ∧ arrival c%2=0 := by
  have z := c.geometry
  refine ⟨by unfold meeting;omega,by unfold outlet arrival meeting;omega,?_⟩
  simp [arrival,meeting,Input.gate,HeadCascade.flight,HeadCascade.base]
  omega

theorem keep : ∀ i≥c.floor, seed c y i=c.seed i := rewind_high _ _ _ _

theorem panel : Panel (seed c y) c.state c.p 0 := by
  have g := c.geometry
  have p := c.ports
  constructor
  · intro i hi
    rw [shift,keep c y _ (by omega)]
    exact c.initial.group i hi
  intro i hi
  rw [shift,keep c y _ (by omega)]
  exact c.initial.high i hi

theorem retained (n : Nat) :
    Panel (run (seed c y) (tick n)) c.state c.p n := (panel c y).forever _

theorem amounts (n r : Nat) (a : radius c.state c.p n≤r) :
    decode (run (seed c y) (tick n)) r=c.state.visit n :=
  (retained c y n).parsed _ a

theorem launch : Channel (run (seed c y) 1473) c c.near := by
  have g := c.geometry
  have eq (i : Int) (h : c.marker-17≤i) : run (seed c y) 1473 i=run c.seed 1473 i :=
    light_cone (fun j l _ => keep c y j (by omega))
  obtain ⟨i,b,d⟩ := c.launch.beacon
  constructor
  · intro j hj;rw [eq _ (by omega),c.launch.packet _ hj]
  · intro j lo hi;rw [eq _ (by omega),c.launch.gap _ lo hi]
  · rw [eq _ (by omega),c.launch.source]
  exact ⟨i,b,by rw [eq _ (by omega),d]⟩

theorem installed : Below (frame (seed c y) (meeting c)) (cache c.floor c.k y) c.floor :=
  rewind_low _ _ _ _

theorem meet (order : c.low≤c.high) :
    Wall (frame (seed c y) (meeting c)) c.floor c.k c.equal y := by
  refine ⟨?_,installed c y⟩
  have a := ((launch c y).writer order).1
  rw [←c.gap,←run_add] at a
  intro i hi
  rw [frame,show c.floor+↑i+↑(meeting c)= -17+↑i by have := place c;omega]
  exact a i hi

theorem drive (order : c.low≤c.high) :
    Outlet (frame (seed c y) (arrival c)) (outlet c) (vote c.k c.equal) y := by
  rw [arrival,add]
  exact (meet c y order).route

theorem selector (order : c.low≤c.high) :
    run (seed c y) (arrival c) (-776)=vote c.k c.equal := by
  have a := (drive c y order).port.bit
  rwa [frame,show outlet c+5+↑(arrival c)= -776 by have := place c;omega] at a

theorem read (order : c.low≤c.high) (arm : c.k=true)
    (r : Nat) (a : radius c.state c.p 2≤r) :
    let v := seed c y
    let s := decode v r
    let u := decode (run v 736) r
    let w := decode (run v 1472) r
    u.a 2=s.a 2+1 ∧ u.a 3=s.a 3 ∧
    (if u.bits.pick then w.a 0=u.a 0+1 ∧ w.a 1=u.a 1
      else w.a 0=u.a 0 ∧ w.a 1=u.a 1+1) ∧
    run v 1473 c.source=u.bits.pick ∧
    run v (arrival c) (-776)=decide (u.a 2=u.a 3) := by
  have e : radius c.state c.p 0≤r := by unfold radius seat tick at *;omega
  have b : radius c.state c.p 1≤r := by unfold radius seat tick at *;omega
  have x : decode (run (seed c y) 736) r=c.state.visit 1 := amounts c y 1 r b
  have z : decode (run (seed c y) 1472) r=c.state.visit 2 := amounts c y 2 r a
  dsimp only
  rw [(panel c y).parsed _ e,x,z,c.upper.2.2,c.upper.1,c.upper.2.1]
  exact ⟨rfl,rfl,c.pick,(launch c y).source,by rw [selector c y order,arm];rfl⟩

end Rule30.HeadFeed
