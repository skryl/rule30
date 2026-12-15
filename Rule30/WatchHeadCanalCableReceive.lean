import Rule30.WatchHeadCanalCableSend

/-! Attach an independently built message at the end of a common
periodic cable. The receiver, pin and all intervening sites stay
untouched up to the exact instant the travelling frontier arrives. -/
namespace Rule30.Cable
open ForwardLoom.Balance (Station)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open ForwardLoom.Scale (detector)

def translate (x : Row) (a : Int) : Row := fun i => x (i-a)

theorem translated (x : Row) (a : Int) (t : Nat) (i : Int) :
    run (translate x a) t i=run x t (i-a) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

variable (s : Station)
def anchor := s.point+↑s.ticks-1
def line := translate cold (anchor s)
def idle := s.stage (line s)
def join (x : Row) : Row := fun i =>
  if i<s.ray then idle s i else translate x (anchor s) i
def front (u t : Nat) := anchor s+cut u t

theorem lineAfter (t : Nat) (i : Int) (h : s.ray+↑t≤i) :
    run (idle s) t i=run cold t (i-anchor s) := by
  have a : ∀j≥s.ray,idle s j=line s j := by
    intro j l
    exact (s.restored (line s)).2 0 (by omega) j (by unfold ForwardLoom.Balance.Station.ray at l;omega)
  have g := Ruler.same a t (i-↑t) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,line,translated] at g
  exact g

theorem carries (x : Row) (t : Nat) (i : Int) (h : s.ray+↑t≤i) :
    run (join s x) t i=run x t (i-anchor s) := by
  have a : ∀j≥s.ray,join s x j=translate x (anchor s) j := fun _ l => if_neg (by omega)
  have g := Ruler.same a t (i-↑t) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,translated] at g
  exact g

theorem edge (x : Row) : Rotor.Front.Pair.Compass.Queue.Flare.Base (join s x) s.edge 47 := by
  intro i h
  rw [join,if_pos (Int.lt_of_lt_of_le h s.limits.1)]
  exact s.wall _ i h

variable {x : Row} {u : Nat}

theorem initial (h : joins x u) (i : Int) (e : i≤anchor s-↑(28*u:Nat)) :
    join s x i=idle s i := by
  rw [join]
  split
  · rfl
  rename_i hi
  have g := lineAfter s 0 i (by omega)
  exact (before h (i-anchor s) (by omega)).trans g.symm

theorem protectedAt (h : joins x u) (g : 30*u≤s.ticks)
    (t : Nat) (e : t≤u) (i : Int) (l : i≤front s u t) :
    run (join s x) t i=run (idle s) t i := by
  by_cases a : s.ray+↑t≤i
  · rw [carries s x t i a,lineAfter s t i a]
    exact intact h t e _ (by unfold front at l;omega)
  have f := (Sluice.ordinary (join s x) (anchor s-↑(28*u:Nat)+1) u).west
    (x:=idle s) (fun j b => initial s h j (by omega))
  exact f t e i (by unfold anchor;unfold ForwardLoom.Balance.Station.ray at a;omega)

theorem agreement (h : joins x u) (g : 30*u≤s.ticks)
    (t : Nat) (i : Int) (l : i≤front s u t) :
    run (join s x) t i=run (idle s) t i := by
  by_cases e : t≤u
  · exact protectedAt s h g t e i l
  have a : ∀j<anchor s-↑u+1,run (join s x) u j=run (idle s) u j :=
    fun j b => protectedAt s h g u (by omega) j (by unfold front cut;omega)
  have q := (Sluice.ordinary (run (join s x) u) (anchor s-↑u+1) (t-u)).west a
    (t-u) (by omega) i (by unfold front cut at l;omega)
  rwa [←run_add,←run_add,Nat.add_sub_of_le (by omega : u≤t)] at q

theorem untouched (h : joins x u) (g : 30*u≤s.ticks) (p : 0<u)
    (t : Nat) (e : t<s.ticks) (i : Int) (l : i≤s.point) :
    run (join s x) t i=run (idle s) t i := by
  apply agreement s h g
  unfold front anchor cut
  omega

theorem pin (h : joins x u) (g : 30*u≤s.ticks) (a : 4∣u) (b : 4∣s.ticks) :
    run (join s x) s.ticks s.point=run x u (port u) := by
  rw [carries s x _ _ (by unfold ForwardLoom.Balance.Station.ray;omega),
    show s.point-anchor s=port s.ticks by unfold anchor port;omega]
  exact deliver h a b (by omega)

end Rule30.Cable
