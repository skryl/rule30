import Rule30.CompassCaliperScale
import Rule30.CompassSpanScale

/-!
The leftmost one moves one site left per tick. During
record tracking the lower head follows that edge with a
variable offset. The upper probe returns to ray −2 before
any progress in time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open CTS (Program)
open Center (Edge)
open Queue (panel data budget limit body)
open ForwardTandem (High opening)
open Pulse (Word)
open Ruler (frame)

structure View where
  row : Row
  lower : Int

def follow (d : Nat) (v : View) : View :=
  ⟨frame v.row (budget d 1),v.lower-2*↑(budget d 1)⟩

def park (d : Nat) (v : View) : View :=
  ⟨frame v.row (budget d 1),v.lower⟩

def Check (v : View) (lit : Bool) (w : View) :=
  w.row=v.row ∧ Scan v.row v.lower lit w.lower

/-- Proof coordinates only. -/
def width (p : Program) (s : Nat) := 2*((panel p).P*s)
def edge (p : Program) (s : Nat) := -2-(↑(width p s):Int)
def ray (p : Program) (s : Nat) := (panel p).tap (Gray.index (s-1))
def holding (p : Program) (s : Nat) (r : Int) : View :=
  ⟨(panel p).stream s,edge p s+2+r⟩
def deck (p : Program) (s : Nat) := holding p s (ray p s)
def edgeView (p : Program) (s : Nat) : View := ⟨(panel p).stream s,edge p s⟩

variable {p : Program} {s n : Nat} {u v w : View} {f g : Bool}

theorem Check.unique (a : Check u f v) (b : Check u g w) : f=g ∧ v=w := by
  obtain ⟨rfl,h⟩ := a.2.unique b.2
  cases v;cases w
  exact ⟨rfl,(View.mk.injEq ..).mpr ⟨a.1.trans b.1.symm,h⟩⟩

theorem leftmost (p : Program) (s : Nat) :
    Edge ((panel p).stream s) (edge p s) := by
  let q := panel p
  rw [q.fromSeed]
  let t := q.P*s+1
  have h : Edge (run q.e.seed t) (0-↑t) := q.e.start.after t
  constructor
  · rw [frame,show edge p s+↑(q.P*s+1:Nat)=0-(↑t:Int) by
      unfold t edge width;dsimp [q];omega]
    exact h.1
  intro i a
  exact h.2 _ (by unfold edge width at a;unfold t;dsimp [q] at *;omega)

theorem stride (p : Program) (s t : Nat) :
    edge p (s+t)=edge p s-2*↑(budget (data p).length t) := by
  change -2-↑(2*((panel p).P*(s+t)):Nat)=edge p s-2*↑((panel p).P*t:Nat)
  rw [Nat.mul_add]
  unfold edge width
  omega

theorem high (p : Program) {s : Nat} (h : 0<s) :
    High ((panel p).stream s) (ray p s) := by
  obtain ⟨m,g⟩ := Gray.boundary (s-1)
  rw [Nat.sub_add_cancel h] at g
  have a := ForwardTandem.top p (Gray.index (s-1)) m
  rw [←g] at a
  exact a

theorem source (p : Program) (s : Nat) : (panel p).stream s (-2)=true :=
  (((panel p).blank ..).mp (((panel p).reset s 0).mpr (by simp))).1

theorem launch (p : Program) (h : 0<s) :
    Check (edgeView p s) true (deck p s) :=
  ⟨rfl,edgeScan (source p s) (high p h) (leftmost p s)⟩

theorem move (p : Program) (s : Nat) (r : Int) :
    follow (data p).length (holding p s r)=holding p (s+1) r := by
  apply View.mk.injEq .. |>.mpr
  refine ⟨(panel p).clock s 1,?_⟩
  dsimp only [holding];rw [stride];omega

theorem touch (p : Program) (h : 0<s) {r : Int} (e : r< -2) :
    Check (holding p s r) (ForwardTandem.blank ((panel p).stream s) r)
      (holding p s (min r (ray p s))) :=
  ⟨rfl,record (source p s) (high p h) (leftmost p s) e⟩

theorem fresh (p : Program) (h : 0<s) {r : Int} (e : r< -2)
    (a : ForwardTandem.blank ((panel p).stream s) r=true) :
    Check (holding p s r) true (deck p s) := by
  have z := high p h
  have b : ray p s<r := by
    by_cases f : r≤ray p s
    · have := (ForwardTandem.clear ..).mp a _ f z.1
      rw [z.2.1] at this;contradiction
    omega
  have t := touch p h e
  rw [a,Int.min_eq_right (Int.le_of_lt b)] at t
  exact t

theorem still (p : Program) (h : 0<s) {r : Int} (e : r< -2)
    (a : ForwardTandem.blank ((panel p).stream s) r=false) :
    Check (holding p s r) false (holding p s r) := by
  have z := high p h
  have b : r≤ray p s := by
    by_cases f : ray p s<r
    · have g : ForwardTandem.blank ((panel p).stream s) r=true :=
        (ForwardTandem.clear ..).mpr (fun _ _ y => z.2.2 _ (by omega) y)
      rw [g] at a;contradiction
    omega
  have t := touch p h e
  rwa [a,Int.min_eq_left b] at t

end Rule30.Rotor.Front.Pair.Compass.Caliper
