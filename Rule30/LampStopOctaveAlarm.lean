import Rule30.LampStopOctaveCycle
import Rule30.LampStopOctaveCompiler
import Rule30.GridRevisitPhaseWheelInput

/-!
A fixed detector and finite launch for the eight-state register.
The last section maps state one to Wheel state one, every other
state to zero. No observer has to decode the arrival time.
-/
namespace Rule30.LampStop.Octave
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past base)
open HiddenFollow.Loop.Refire (East)
set_option exponentiation.threshold 2000

def origin (D n : Nat) := Wheel.origin D 0+297+1224*↑n
def west (D : Nat) (v : List Op) :=
  tape (origin D v.length) v (placePart .probe (origin D 0) (Wheel.receiver D 0))
def steps (v : List Op) := 3552*v.length+7003
def limit (D n : Nat) := Wheel.limit D 0-4*↑(3552*n+897:Nat)
def launch (w : Row) (j : Int) (i : Fin 8) : Row :=
  fun r => if r<j then w r else (cap i).testBit (r-j).toNat
def install (i : Fin 8) (v : List Op) :=
  launch (west (steps v) v) (origin (steps v) v.length) i

variable {z w : Row} {j : Int} {i : Fin 8} {D t : Nat} {v : List Op}

theorem starts (w : Row) (j : Int) (i : Fin 8) :
    Edge (launch w j i) j .a i ∧ ∀r,r<j → launch w j i r=w r := by
  have h : East (launch w j i) j (cap i) := by
    intro r
    rw [launch,if_neg (by omega),show (j+↑r-j).toNat=r by omega]
  have e := (by decide +kernel : ∀i,HiddenFollow.Phase.Bridge.check
    (Lane.a.state i) (Lane.a.offset i) 4 (cap i)=true) i
  exact ⟨HiddenFollow.Phase.Bridge.verified h e,fun r l => if_pos l⟩

theorem silent (w : Row) (j : Int) (i : Fin 8) (r : Int) (u : j+305≤r) :
    launch w j i r=false := by
  have h : cap i%2^305=cap i := Nat.mod_eq_of_lt ((by decide : ∀i,cap i<2^305) i)
  rw [launch,if_neg (by omega),←h,Nat.testBit_mod_two_pow,decide_eq_false (by omega),
    Bool.false_and]

theorem transform (f : Fin 8 → Fin 8) (h : Edge z j .a i)
    (u : ∀r,r<j → z r=tape j (compile f) w r) :
    Edge (run z 426240) (j-146880) .a (f i) ∧
    ∀r,r<j-146880 → run z 426240 r=w r := by
  have g := flow h u
  rw [size,correct] at g
  exact g

theorem through (i : Fin 8) (u v : List Op) :
    let D := steps (u++v)
    let y := run (install i (u++v)) (3552*u.length)
    Edge y (origin D v.length) .a (execute u i) ∧
    ∀r,r<origin D v.length → y r=west D v r := by
  let D := steps (u++v)
  obtain ⟨a,b⟩ := starts (west D (u++v)) (origin D (u++v).length) i
  conv at b => intro r l; rhs; rw [west,tape_append]
  have g := flow a b
  rw [show origin D (u++v).length-1224*↑u.length=origin D v.length by
    rw [List.length_append];unfold origin;omega] at g
  exact g

def report (i : Fin 8) : Fin 4 := if i=1 then 1 else 0

private theorem adapt (h : Edge z j .b (Part.probe.send i)) :
    Wheel.Edge z j .a (report i) := by
  have e := (by decide +kernel : ∀i,
      Lane.b.state (Part.probe.send i)=Wheel.Lane.a.state (report i) ∧
      Lane.b.offset (Part.probe.send i)=Wheel.Lane.a.offset (report i)) i
  rw [Edge,e.1,e.2] at h
  exact h

theorem finish (h : Edge z (origin D v.length) .a i)
    (w : ∀r,r<origin D v.length → z r=west D v r) :
    Wheel.Edge (run z (3552*v.length+897)) (Wheel.origin D 0) .a (report (execute v i)) ∧
    ∀r,r<Wheel.origin D 0 → run z (3552*v.length+897) r=Wheel.receiver D 0 r := by
  unfold west at w
  obtain ⟨a,b⟩ := flow h w
  rw [show origin D v.length-1224*↑v.length=origin D 0 by unfold origin;omega] at a b
  obtain ⟨c,d⟩ := pass (a:=.probe) a b
  rw [show Part.probe.port (origin D 0)=Wheel.origin D 0 by
    simp only [Part.port,Part.cost,origin];omega,←run_add] at c d
  exact ⟨adapt c,d⟩

theorem trigger (q : 3552*v.length+7003+t=D)
    (h : Edge (run z t) (origin D v.length) .a i)
    (w : ∀r,r<origin D v.length → run z t r=west D v r) (s : Nat) :
    detector.fires (run z s) ↔ s=Dock.date D ∧ execute v i=1 := by
  obtain ⟨a,b⟩ := finish h w
  rw [←run_add] at a b
  rw [Wheel.detect (t:=t+(3552*v.length+897)) (n:=0) (by omega) a b s]
  exact and_congr_right fun _ => (by decide : ∀i,Wheel.advance (report i) 0=1 ↔ i=1) _

theorem fires (i : Fin 8) (v : List Op) (s : Nat) :
    detector.fires (run (install i v) s) ↔ s=Dock.date (steps v) ∧ execute v i=1 := by
  obtain ⟨a,b⟩ := starts (west (steps v) v) (origin (steps v) v.length) i
  exact trigger (v:=v) (t:=0) rfl a b s

theorem all_maps (f : Fin 8 → Fin 8) (i : Fin 8) (s : Nat) :
    detector.fires (run (install i (compile f)) s) ↔
    s=Dock.date 433243 ∧ f i=1 := by
  rw [fires,correct,steps,size]

theorem exterior (D : Nat) (v : List Op) : Past (west D v) (limit D v.length) := by
  have p : Wheel.limit D 0≤Wheel.origin D 0 := by
    unfold Wheel.limit Wheel.origin base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    unfold HiddenTile.Buffer.center
    omega
  have e := placePart_finite (a:=.probe) (j:=origin D 0) (Wheel.exterior D 0) (by
    simp only [Part.port,Part.cost,origin];omega)
  have g := tape_finite v (j:=origin D v.length) e (by
    simp only [origin,Part.cost];omega)
  rw [show Wheel.limit D 0-4*↑Part.probe.cost-4*↑(3552*v.length:Nat)=limit D v.length by
    simp only [limit,Part.cost];omega] at g
  exact g

theorem outside (i : Fin 8) (v : List Op) :
    let D := steps v
    Past (install i v) (limit D v.length) ∧
    ∀r,origin D v.length+305≤r → install i v r=false := by
  let D := steps v
  refine ⟨?_,silent _ _ _⟩
  intro r h
  have l : limit D v.length≤origin D v.length := by
    unfold limit origin Wheel.limit Wheel.origin base Dock.port HiddenTile.Turn.origin
      HiddenTile.Turn.port HiddenTile.Buffer.center
    omega
  change r<limit D v.length at h
  rw [install,(starts _ _ _).2 r (show r<origin D v.length by omega)]
  exact exterior D v _ h

end Rule30.LampStop.Octave
