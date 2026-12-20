import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorLoad

/-!
Higher stages of the same physical register. On the 272-tick section
the first distinguishing ray at stage i toggles every 2^i epochs.
The sender and the three lower pins are on the same orbit. Only the
interpretation of n simultaneous taps as an integer uses a decoder.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
open Arithmetic (Tape Transform Unitriangular Agree iterate)
open LampStop.Octave.Half.Band (Idle)
open TrackSpool.Quotient.Delay
open Ruler (frame)
open Switch (drive)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

def free := drive true false

theorem advance (t u : Nat) (v : Tape) :
    flow free (272*t+u) v=flow free u (flow free (272*t) v) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : Delay.input free (272*t+u)=Delay.input free u := by
      simp only [Delay.input,free,drive,if_true,Table.clock,show (25+(272*t+u))%68=(25+u)%68 by omega]
    rw [←Nat.add_assoc]
    simp only [flow,ih,e]

theorem spread {v : Tape} {n : Nat} (a : Accumulator.Front v n)
    (s : LampStop.Octave.Half.Band.Clock) (u : Nat) :
    Accumulator.Front (flow s u v) (n+2*u) := by
  induction u with
  | zero => exact a
  | succ u ih =>
    rw [flow,show n+2*(u+1)=n+2*u+2 by omega]
    exact ih.next _

structure Tower where
  seed : Tape
  width : Nat
  last : Accumulator.Front seed width

def tower (t : Nat) (r : Reg) : Tower where
  seed := base t r
  width := 18+2*Dense.mark t
  last := by
    have u : Accumulator.Front (stock t r) 18 := by
      constructor
      · simp [stock]
      intro i l
      rw [stock,if_neg (by omega),decide_eq_false (by omega)]
    exact Rotor.spread u _ _

namespace Tower
variable (a : Tower)

def step : Transform := fun v =>
  Time.toggle a.seed (flow free 272 (Time.toggle a.seed v))

def raw (m : Nat) := flow free (272*m) a.seed

theorem state (m : Nat) :
    iterate a.step m Odometer.blank=Time.toggle a.seed (a.raw m) := by
  induction m with
  | zero =>
    funext i
    change false=(a.seed i ^^ a.seed i)
    simp
  | succ m ih =>
    rw [iterate]
    change a.step (iterate a.step m Odometer.blank)=_
    rw [ih,step,Time.twice,raw,raw,Nat.mul_succ,Rotor.advance]

def clock : Odometer.Clock where
  step := a.step
  lawful := ((Time.lawful _).comp (law free 272)).comp (Time.lawful _)
  bound := fun i => a.width+2*(272*2^i)
  live := by
    intro i
    have u : 0<2^i := Nat.two_pow_pos _
    rw [a.state,Time.toggle,raw,(Rotor.spread a.last free (272*2^i)).1,a.last.2 _ (by omega)]
    rfl

def tap (i : Nat) := a.clock.tap i
def site (j : Int) (i : Nat) := j-1-↑(a.tap i)

theorem physical (m : Nat) :
    a.raw m=Time.toggle a.seed (a.clock.state m) := by
  change a.raw m=Time.toggle a.seed (iterate a.step m Odometer.blank)
  rw [state,Time.twice]

theorem grows (i : Nat) : a.tap i<a.tap (i+1) := a.clock.grows i

theorem bounds (i : Nat) : i≤a.tap i ∧ a.tap i≤a.width+544*2^i := by
  have b : a.tap i≤a.width+2*(272*2^i) := a.clock.bounded i
  refine ⟨?_,by omega⟩
  induction i with
  | zero => omega
  | succ i ih =>
    have h := a.grows i
    have d : a.tap i≤a.width+2*(272*2^i) := a.clock.bounded i
    omega

theorem prior (m i : Nat) : Agree (a.tap i) (a.raw (m+2^i)) (a.raw m) := by
  rw [a.physical,a.physical]
  exact a.clock.same (Time.lawful _) m i

theorem flip (m i : Nat) : a.raw (m+2^i) (a.tap i)=(!a.raw m (a.tap i)) := by
  rw [a.physical,a.physical]
  exact a.clock.flip (Time.lawful _) m i

theorem exact (m n : Nat) :
    a.clock.decode (Time.toggle a.seed) (a.raw m) n=m%2^n := by
  rw [a.physical]
  exact a.clock.read (Time.lawful _) _ n m (fun _ _ => rfl)

def On (x : Row) (j : Int) (k : Nat) :=
  Idle free x j (272*k) ∧ Time.west x j=a.seed

variable {a : Tower} {x : Row} {j : Int} {k : Nat}

theorem On.orbit (h : a.On x j k) (m : Nat) (l : m≤k) :
    Time.west (frame x (272*m)) j=a.raw m := by
  have y : Idle free x j (272*m) := fun i u => h.1 i (by omega)
  rw [Delay.physical y,h.2]
  rfl

theorem On.bit (h : a.On x j k) (m i : Nat) (l : m+2^i≤k) :
    frame x (272*(m+2^i)) (a.site j i)=(!frame x (272*m) (a.site j i)) := by
  change Time.west (frame x (272*(m+2^i))) j (a.tap i)=(!Time.west (frame x (272*m)) j (a.tap i))
  rw [h.orbit _ l,h.orbit m (by have := Nat.two_pow_pos i;omega),a.flip]

theorem On.count (h : a.On x j k) (m n : Nat) (l : m≤k) :
    a.clock.decode (Time.toggle a.seed) (Time.west (frame x (272*m)) j) n=m%2^n := by
  rw [h.orbit m l,a.exact]

end Tower

theorem full {x : Row} {j : Int} {p t k : Nat} {c : Bool}
    (h : Fetch.Signal x j p (t+34*(8*k)) c) (r : Reg) :
    let y := frame (mount x j p t r) (Dense.mark t)
    Live y (Dense.pivot j) k c r ∧ (tower t r).On y (Dense.pivot j) k := by
  refine ⟨loaded h r,?_,?_⟩
  · exact (loaded h r).1.1
  · dsimp only [tower]
    exact Rotor.origin h r

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
