import Rule30.HiddenTileHollyBeat

/-! Two runs sharing a program and any two input values give
the same trace at −850 except for the single input test. -/
namespace Rule30.HiddenTile.Holly.Home
open Recurrent (frame)
open Routing.Op (LeftEq)
open Fir (view)

variable {x y v : Row} {p q : Phase} {i a : Value} {t : Nat} {j : Int} {f : Map}

theorem sameWest (g : LeftEq x y) (h : LeftEq v y) (l : j+↑t<0) :
    run x t j=run v t j := by
  apply light_cone
  intro k _ r
  rw [g _ (by omega),h _ (by omega)]

theorem resume (x : Row) (j : Int) (n t : Nat) :
    run x (13*n+t) j=run (frame x n) t (j+6*↑n) := by
  have e : frame x n=view (run x (13*n)) (-6*↑n) := by
    funext k
    rw [frame,view]
    congr 1;omega
  rw [e,Fir.view_run,run_add,view]
  congr 1;omega

theorem behind (ks : Code) (g : Held x (load ks y) p) (h : Held v (load ks y) q)
    (l : t≤13*cost ks) (r : j+6*↑(cost ks)< -65) : run x t j=run v t j := by
  induction ks generalizing x v p q t j with
  | nil =>
    rw [cost] at l r
    exact sameWest g.base h.base (by omega)
  | cons k ks ih =>
    rw [cost] at l r
    by_cases a : t<13*(cmds k).length
    · have e : (cmds k).length≤5 := (by decide : ∀i : Key,(cmds i).length≤5) k
      exact sameWest g.base h.base (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*(cmds k).length≤t by omega)
    rw [resume,resume v]
    have next {z : Row} {b : Phase} (m : Held z (load (k::ks) y) b) :
        Held (frame z (cmds k).length) (load ks y) (act k b) := by
      have w := Held.step (a:=[k]) (y:=load ks y) m
      rw [cost,cost,Nat.add_zero] at w
      exact w
    exact ih (next g) (next h) (by omega) (by omega)

def Cycle (x : Row) (i : Value) (f : Map) (y : Row) := Packet x (turn f y) i

theorem Cycle.before (g : Cycle x i f y) (h : Cycle v a f y) (l : t≤965) :
    run x t (-850)=run v t (-850) := by
  by_cases b : t<325
  · exact sameWest g.base h.base (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
  rw [resume,resume v]
  let z := cold (arm 5752 (tail f y))
  exact sameWest (sent (y:=z) g).base (sent (y:=z) h).base (by omega)

theorem Cycle.signal (g : Cycle x i f y) : Launched (start x) 5752 (label i) (tail f y) :=
  Flight.launching ⟨by decide,g⟩

theorem Cycle.transit (g : Cycle x i f y) (h : Cycle v a f y) (l : 965≤t) (u : t≤59241)
    (d : t≠1291) : run x t (-850)=run v t (-850) := by
  have e := g.signal.same h.signal (t:=t-965) (by omega) (by omega)
  rwa [start,start,Fir.view_run,Fir.view_run,←run_add,←run_add,
    show 965+(t-965)=t by omega,view,view,show (-790:Int)+(-60)= -850 by decide] at e

theorem Cycle.after (g : Cycle x i f y) (h : Cycle v a f y) (l : 59241≤t) (u : t≤69537) :
    run x t (-850)=run v t (-850) := by
  have next {z : Row} {b : Value} (r : Cycle z b f y) :
      Packet (view (run z 59241) 4752) (write (control f) y) (arrive (label b)) := by
    have w := Flight.read (n:=5752) (f:=f) (y:=y) (x:=z) (i:=b) ⟨by decide,r⟩
    exact w
  have e := behind (operations (control f)) (y:=y) (next g) (next h)
    (t:=t-59241) (j:= -5602) (by rw [operations.cost];omega) (by rw [operations.cost];decide)
  rwa [Fir.view_run,Fir.view_run,←run_add,←run_add,
    show 59241+(t-59241)=t by omega,view,view,show (4752:Int)+(-5602)= -850 by decide] at e

theorem Cycle.equal (g : Cycle x i f y) (h : Cycle v a f y) (l : t≤69537) (d : t≠1291) :
    run x t (-850)=run v t (-850) := by
  by_cases e : t≤965
  · exact g.before h e
  by_cases b : t≤59241
  · exact g.transit h (by omega) b d
  exact g.after h (by omega) l

theorem Cycle.gate (g : Cycle x i f y) :
    run x 1290 (-851)=true ∧ run x 1290 (-850)=false ∧
    run x 1290 (-849)=decide (i=4) := by
  have b := g.signal.free.gate
  rw [start,Fir.view_run,←run_add] at b
  change run x 1290 (-851)=true ∧ run x 1290 (-850)=false ∧
    run x 1290 (-849)=decide (label i=0) at b
  rwa [show decide (i=4)=decide (label i=0) from
    (by decide : ∀v : Value,decide (v=4)=decide (label v=0)) i]

theorem Cycle.pulse (g : Cycle x i f y) : run x 1291 (-850)=decide (i≠4) := by
  change localRule (run x 1290 (-851)) (run x 1290 (-850)) (run x 1290 (-849))=_
  rw [g.gate.1,g.gate.2.1,g.gate.2.2]
  exact (by decide : ∀v : Value,localRule true false (decide (v=4))=decide (v≠4)) i

end Rule30.HiddenTile.Holly.Home
