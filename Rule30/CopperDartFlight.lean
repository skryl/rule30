import Rule30.CopperDartRank

/-! The head travels west and the second symbol follows its own eastbound
rank ray. Their free separation shrinks by two each tick until the gate. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

def flight (g : Nat) := (g-2)/2
def even (g : Nat) := decide (g%2=0)
def east (g : Nat) : Int := if g=1 then 34 else 31
def west (g : Nat) : Int := if g=1 then 33 else 28+↑(even g).toNat
def port (g : Nat) : Int := 0-↑(flight g)-east g
def Band (x : Row) (l r : Int) (a b : Bool) :=
  x r=a ∧ x l=(!b) ∧ ∀i,l<i → i<r → x i=false

variable {g : Nat} {x : Row} {a b : Bool}

theorem shape (p : 0<g) :
    0<west g ∧ west g<east g ∧ east g-west g+2*↑(flight g)=g := by
  by_cases u : g=1
  · subst g;decide
  rw [west,east,if_neg u,if_neg u,even,flight]
  by_cases z : g%2=0
  · rw [decide_eq_true z];simp;omega
  rw [decide_eq_false z];simp;omega

theorem placement (p : 0<g) :
    port g+east g=0-↑(flight g) ∧ port g+west g=0-↑g+↑(flight g) := by
  have := shape p
  unfold port
  omega

theorem passage (s : Band x (0-↑g) 0 a b) (t : Nat) (u : 2*t<g) :
    Band (run x t) (0-↑g+↑t) (0-↑t) a b := by
  by_cases e : t=0
  · subst t
    simpa only [Int.natCast_zero,Int.zero_sub,Int.neg_zero,Int.add_zero,run] using s
  obtain ⟨r,l,z⟩ := s
  refine ⟨?_,?_,?_⟩
  · rw [show (0:Int)-↑t=0-2*↑t+↑t by omega,
      HeadBoundary.clear (by omega) (fun i f k => z i (by omega) (by omega)),
      z _ (by omega) (by omega),show (0:Int)-2*↑t+2*↑t=0 by omega,r]
    simp
  · rw [HeadBoundary.clear (by omega) (fun i f k => z i (by omega) (by omega)),l,
      z _ (by omega) (by omega)]
    simp
  intro i m n
  rw [show i=i-↑t+↑t by omega,
    HeadBoundary.clear (by omega) (fun j f k => z j (by omega) (by omega)),
    z _ (by omega) (by omega),z _ (by omega) (by omega)]
  rfl

theorem crossing (s : Band x (0-↑g) 0 a b) (p : 0<g) :
    Band (run x (flight g)) (port g+west g) (port g+east g) a b := by
  rw [(placement p).1,(placement p).2]
  exact passage s _ (by unfold flight;omega)

end Rule30.Copper.Dart
