import Rule30.BobbinRelayRailTwinRear
import Rule30.BobbinRelayRailTwinFront0
import Rule30.BobbinRelayRailTwinFront1
import Rule30.BobbinRelayRailTwinFront2
import Rule30.BobbinRelayRailTwinFront3
import Rule30.BobbinRelayRailTwinFront4
import Rule30.BobbinRelayRailTwinSample
import Rule30.BobbinRelayRailTwinBoot

/-!
A common pulse train supports two independent counts, measured
relative to two references. Each instruction is 2619 literal rays.
There is no operation on the orbit between consecutive records.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev Code := Fin 5
abbrev Program := Nat → Code
def alpha (i : Code) := if i=0 then 117 else if i=1 then 119 else 118

theorem next (i : Code) {x : Tape} {n a b : Nat} (hn : 2≤n)
    (h : Ahead x n a) (v : At x n (Short.line (b+1))) (w : Window x n 2619 (word i)) :
    Ahead x (n+2619) (a+alpha i) ∧ At x (n+2619) (Short.line (b+delta i+1)) := by
  have u := (Short.extra v).1
  refine ⟨?_,?_⟩
  · have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := (by decide : ∀ i : Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i
    rcases e with rfl|rfl|rfl|rfl|rfl
    · exact Front0.active hn u h w
    · exact Front1.active hn u h w
    · exact Front2.active hn u h w
    · exact Front3.active hn u h w
    · exact Front4.active hn u h w
  · rw [show b+delta i+1=b+1+delta i by omega]
    exact rear i v w

def ray (j : Nat) := 25+2619*j
def load (f : Program) : Tape := fun i => word (f (i/2619)) (i%2619)
def seed (f : Program) := start (load f)
def total (d : Code → Nat) (f : Program) : Nat → Nat
  | 0 => 0
  | j+1 => total d f j + d (f j)

theorem instruction (f : Program) (j : Nat) :
    Window (seed f) (ray j+1) 2619 (word (f j)) := by
  intro i hi
  rw [show ray j+1+i=26+(2619*j+i) by unfold ray;omega]
  change drop (seed f) 26 (2619*j+i)=_
  rw [seed,(boot _).2.2,load,show (2619*j+i)/2619=j by omega,show (2619*j+i)%2619=i by omega]

theorem machine (f : Program) (j : Nat) :
    Ahead (seed f) (ray j+1) (total alpha f j) ∧
    At (seed f) (ray j+1) (Short.line (total delta f j+1)) := by
  induction j with
  | zero =>
    obtain ⟨a,b,_⟩ := boot (load f)
    exact ⟨⟨rfl,b⟩,a⟩
  | succ j ih =>
    rw [show ray (j+1)+1=ray j+1+2619 by unfold ray;omega,total,total]
    exact next (f j) (by unfold ray;omega) ih.1 ih.2 (instruction f j)

theorem bound (f : Program) (j : Nat) : total delta f j≤22*j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [total]
    have l : delta (f j) ≤ 22 := (by decide : ∀ i : Fin 5, delta i≤22) _
    omega

theorem measured (f : Program) (j r s : Nat) (u : r≤total alpha f j) (v : s≤total delta f j) :
    atTime (seed f) (15*r) (ray j)=(r != total alpha f j) ∧
    atTime (seed f) (date (ray j+1) (15*(s+1)+1)) (ray j)=(s==total delta f j) ∧
    atTime (seed f) (2^(ray j+1)+15*r) (ray j)=(r != total alpha f j) := by
  obtain ⟨a,b⟩ := machine f j
  have t := bound f j
  have e := both a b u (s:=s+1) (by omega) (by unfold ray;omega)
  by_cases c : s=total delta f j <;> simpa [c] using e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
