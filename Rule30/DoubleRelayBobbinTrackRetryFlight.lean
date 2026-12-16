import Rule30.DoubleRelayBobbinTrackRetryWest

/-! A single pair of adjacent sites suffices at arbitrarily long
westward flight distances, if the duration is prescribed. Two dark
columns up to the arrival force the full initial cone between them
to be blank, so either kind of live head invalidates the trace. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Coupler.Surge (Hit)
set_option Elab.async false

def Dark (x : Row) (s : Int) (n : Nat) :=
  ∀t,t<n → run x t (s-1)=false ∧ run x t s=false

theorem expand {x : Row} {s : Int} {n : Nat} (h : Dark x s (n+1)) :
    Dark x (s-1) n ∧ Dark x (s+1) n := by
  have f (i : Nat) (l : i<n) :
      run x i (s-1-1)=false ∧ run x i (s+1)=false := by
    obtain ⟨a,b⟩ := h i (by omega)
    obtain ⟨u,v⟩ := h (i+1) (by omega)
    rw [run,Rule30.step,Int.sub_add_cancel,a,b] at u
    rw [run,Rule30.step,a,b] at v
    simpa [localRule] using And.intro u v
  constructor
  · exact fun i l => ⟨(f i l).1,(h i (by omega)).1⟩
  intro i l
  rw [Int.add_sub_cancel]
  exact ⟨(h i (by omega)).2,(f i l).2⟩

theorem cover {x : Row} {s : Int} {n : Nat} (h : Dark x s n)
    (i : Int) (l : s-↑n≤i) (g : i<s+↑n) : x i=false := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases a : i<s-1
    · exact ih (expand h).1 (by omega) (by omega)
    by_cases b : s<i
    · exact ih (expand h).2 (by omega) (by omega)
    have e : i=s-1 ∨ i=s := by omega
    rcases e with rfl|rfl
    · exact (h 0 (by omega)).1
    exact (h 0 (by omega)).2

def Pair (x : Row) (s : Int) (d : Nat) :=
  Dark x s d ∧ Hit x s d ∧ Hit x (s-1) (d+1)

def catchAt (q : Panel) (j r k d : Nat) (x : Row) :=
  Pair (send q j r k x) (q.source-↑d) d

variable (q : Panel) (j r k d : Nat)

theorem dark_passes (l : 2*d+3<q.distance (j+3+r)) :
    catchAt q j r k d (q.deck j []) := by
  obtain ⟨p,g⟩ := Copper.corridor q _ _ (clear q j r k)
  have a := Coupler.Surge.front p g d (by omega)
  have b := Coupler.Surge.front p g (d+1) (by omega)
  rw [show q.source-↑(d+1:Nat)=q.source-↑d-1 by omega] at b
  exact ⟨fun t h => ⟨b.1 t (by omega),a.1 t h⟩,a,b⟩

theorem blocked (l : q.distance (j+2)≤2*d) (b : Bool) (v : Word) :
    ¬Dark (send q j r k (q.deck j (b::v))) (q.source-↑d) d := by
  have e {x : Row} {i : Nat} (u : q.distance i≤2*d) (h : q.touch x i)
      (z : Dark x (q.source-↑d) d) : False := by
    have a := q.geometry i
    exact Bool.false_ne_true ((cover z (q.tap i) (by omega) (by omega)).symm.trans h.2)
  cases b
  · exact e l (low q j r k v)
  have g : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  exact e (by omega) (high q j r k v)

theorem pair_iff (w : Word) (a : q.distance (j+2)≤2*d) (b : 2*d+3<q.distance (j+3+r)) :
    catchAt q j r k d (q.deck j w) ↔ w=[] := by
  cases w with
  | nil => exact iff_of_true (dark_passes q j r k d b) rfl
  | cons b v => exact iff_of_false (fun h => blocked q j r k d a b v h.1) (by simp)

theorem long (w : Word) (l : q.distance (j+2)≤2*d) :
    catchAt q j (2*d) k d (q.deck j w) ↔ w=[] :=
  pair_iff q j _ k d w l (by have := distance q (j+3+2*d);omega)

theorem pair_frame (x : Row) (t : Nat) (s : Int) (n : Nat) :
    Pair (Ruler.frame x t) s n ↔ Pair (run x t) (s+↑t) n := by
  have a (i : Nat) (b : Int) : run (Ruler.frame x t) i b=run (run x t) i (b+↑t) := by
    have z := congrFun (Ruler.add x t i) (b-↑i)
    rw [Ruler.frame,Ruler.frame,show b-↑i+↑(t+i:Nat)=b+↑t by omega,Int.sub_add_cancel] at z
    rw [←z,run_add]
  simp only [Pair,Dark,Hit,a,show s-1+↑t=s+↑t-1 by omega]

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
