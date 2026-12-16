import Rule30.HiddenTileHollySixteenTenTagAlarm

/-! Every live data bit and length flag can be read directly at fixed
time and space offsets. The first length flag is the alarm column. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag
open Ivy.Fifo (Word)
open Fir (view)
open Rule30.Packet (Has evolve)

abbrev Tap := Nat × Int
def tap (r : Fin 5) (flag : Bool) : Tap :=
  [(31,-12),(1330,-749),(4,9),(1,3),(9,12),(1,15),(17,2),(17,2),(16,5),(16,5)][2*r.val+flag.toNat]!
def raw (x : Row) (p : Tap) := run x (13+p.1) p.2
def observed (i : State) (p : Tap) :=
  (evolve (sector (key i)) p.1).testBit (1286+p.2-↑p.1).toNat
def expected (w : Word) (r : Fin 5) (flag : Bool) : Bool :=
  if flag then decide (r.val<w.length) else w[r.val]?.getD false

set_option maxHeartbeats 25000000
set_option maxRecDepth 5000

private theorem bounds (r : Fin 5) (b : Bool) (l : ¬(r=0 ∧ b=true)) :
    let p := tap r b
    0≤1286+p.2-↑p.1 ∧ (1286+p.2-↑p.1).toNat+1+2*p.1≤1308 := by decide +revert +kernel

private theorem check (i : State) (r : Fin 5) (b : Bool) (l : ¬(r=0 ∧ b=true)) :
    observed i (tap r b)=expected (tape i) r b := by decide +revert +kernel

variable {x y : Row} {i : State} {k : Nat}

theorem capture (g : Present x (turn k y) i) (r : Fin 5) (b : Bool) :
    raw x (tap r b)=expected (tape i) r b := by
  by_cases l : r=0 ∧ b=true
  · obtain ⟨rfl,rfl⟩ := l
    exact (signal g).trans ((by decide +kernel :
      ∀j : State,decide (j≠0)=expected (tape j) 0 true) i)
  let p := tap r b
  have a : 0≤1286+p.2-↑p.1 ∧ (1286+p.2-↑p.1).toNat+1+2*p.1≤1308 := bounds _ _ l
  have h := sent (y:=cold (arm 1070 (receiver k y))) g
  have w : Has (Recurrent.frame x 1) (-1280+↑(1280:Nat)) (Sixteen.length (key i)) (Sixteen.stem (key i)) := by
    simpa using h.word
  have d : 28≤Sixteen.length (key i) := (by decide +kernel : ∀j : State,28≤Sixteen.length (key j)) i
  have z := ((zeros h.base).append w).after (m:=(1286+p.2-↑p.1).toNat+1) p.1 (by omega)
    (1286+p.2-↑p.1).toNat (by omega)
  have f : Recurrent.frame x 1=view (run x 13) (-6) := by
    funext u;rw [Recurrent.frame,view];congr 1;omega
  rw [f,Fir.view_run,view,←run_add,show (-6:Int)+(-1280+↑p.1+↑(1286+p.2-↑p.1).toNat)=p.2 by omega] at z
  exact z.symm.trans (check i _ _ l)

theorem read (g : Present x (supply 0) i) (n : Nat) (r : Fin 5) (b : Bool) :
    run x (period*n+(13+(tap r b).1)) (tap r b).2=expected (reaches i n) r b := by
  rw [run_add,←(correct i n).2]
  exact capture (ready g n) r b

theorem finite (i : State) (n : Nat) : (reaches i n).length≤5 := by
  rw [←(correct i n).2]
  exact (by decide +kernel : ∀v : State,(tape v).length≤5) _

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag
