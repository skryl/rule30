import Rule30.QueueVetoFrontResult

/-! Feed an arbitrary bit to the entire fixed receiver from release.
The east can differ arbitrarily, including below the original head,
provided the blank strip and prepared west survive until release. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

def target := point fixed w b (base w b) 0
def clean := run (start fixed w b)
def Finish (y : Nat → Row) (z : Bool) :=
  (z=false → Watched.alarm.fires (y (report fixed w b)) ∧
    ∀ t<report fixed w b, ¬Watched.alarm.fires (y t)) ∧
  (z=true → ∀ t, ¬Watched.alarm.fires (y t))

structure Ready (y : Nat → Row) (z : Bool) : Prop where
  safe : ∀ t<base w b, ¬Watched.alarm.fires (y t)
  future : ∀ t, y (base w b+t)=run (y (base w b)) t
  west : ∀ i<target w b, y (base w b) i=clean w b (base w b) i
  input : y (base w b) (target w b)=z

theorem address : target w b=origin w.length+↑(flight w.length) := by
  have e := exposure w b 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Int.natCast_zero,Int.mul_zero,aim] at e
  have f : (fixed w b).tick=base w b+flight w.length := rfl
  rw [f,Nat.add_sub_cancel_left] at e
  exact e

variable {w b} {y : Nat → Row} {z : Bool}

theorem Ready.same (a : Ready w b y z) (t : Nat) (i : Int) (h : i<target w b-↑t) :
    y (base w b+t) i=clean w b (base w b+t) i := by
  rw [a.future,clean,run_add]
  exact light_cone (fun j _ g => a.west j (by omega))

theorem Ready.pulse (a : Ready w b y z) (t : Nat) (l : t≤flight w.length) :
    y (base w b+t) (target w b-↑t)=z := by
  induction t with
  | zero => simpa using a.input
  | succ t ih =>
    have q := ih (by omega)
    have d (i : Int) (g : target w b-↑t-2≤i) (k : i<target w b-↑t) :
        y (base w b+t) i=false := by
      have e : aim fixed w b (base w b+t)=target w b-↑t := by
        rw [aim,address,show (fixed w b).tick=base w b+flight w.length from rfl]
        omega
      rw [a.same _ _ k]
      exact emptyWest w b _ (by omega : t≤flight w.length) i (by omega) (by omega)
    rw [a.future,run,←a.future,step,d _ (by omega) (by omega),d _ (by omega) (by omega),
      show target w b-↑(t+1:Nat)+1=target w b-↑t by omega,q]
    simp [localRule]

theorem Ready.result (a : Ready w b y z) : Finish w b y z := by
  let T := (fixed w b).tick
  have f : T=base w b+flight w.length := rfl
  have s (t : Nat) (l : t≤T) (g : base w b≤t) (i : Int) (k : i<origin w.length) :
      y t i=run (start fixed w b) t i := by
    have d := a.same (t-base w b) i (by rw [address];omega)
    rwa [Nat.add_sub_of_le g] at d
  have v (t : Nat) (l : t<T) : ¬Watched.alarm.fires (y t) := by
    by_cases g : t<base w b
    · exact a.safe t g
    have e := prior fixed w b t l
    have h : (1:Int)<origin w.length := by unfold origin;omega
    rw [atZero,hit] at e ⊢
    rwa [s _ (by omega) (by omega) 0 (by omega),s _ (by omega) (by omega) (0+1) (by omega)]
  have m : Coupler.Panel (y T) (hub w.length) :=
    (panel fixed w b).free (s T (Nat.le_refl _) (by omega))
  have p : y T (origin w.length)=z := by
    have q := a.pulse _ (Nat.le_refl _)
    rwa [address,Int.add_sub_cancel] at q
  have j (t : Nat) : y (T+t)=run (y T) t := by
    rw [f,Nat.add_assoc,a.future,a.future,run_add]
  have r : report fixed w b=T+(72+129*links w.length) := rfl
  constructor
  · intro d
    have e := ignition m (p.trans d)
    constructor
    · rw [r,j]
      exact e.1
    intro t h
    by_cases l : t<T
    · exact v _ l
    rw [show t=T+(t-T) by omega,j]
    exact e.2 _ (by omega)
  intro d t
  by_cases l : t<T
  · exact v _ l
  rw [show t=T+(t-T) by omega,j]
  exact silence m (p.trans d) _

end Rule30.QueueVeto.Frontier.Trace
