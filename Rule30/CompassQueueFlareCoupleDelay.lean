import Rule30.CompassQueueFlareCoupleBound

/-! The switch runs a length-selected sequence of identities before
the first data command. Every possible first marked launch is earlier.
The raw Queue clock starts immediately and continues uninterrupted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple.Scheme
open Pulse (Word)
open CTS (initial next)
open Focus.Path (state elapsed)
open Plan (Target)
open ForwardLoom.Switch (build Command applyTo)
open Prefix (alarm)

variable {p : Target} (s : Scheme p)

def wait (n : Nat) := maximum p n (s.bound n)
def hold (n : Nat) := List.replicate (s.wait n) (id : Command)
def ops (w : Word) := build (s.hold w.length++s.commands w)
def message (w : Word) := 21736*(s.wait w.length+(s.commands w).length)+16
def code := Couple.code p.prog s.ops (fun _ => s.init)
def clock (w : Word) := Couple.clock p.prog (s.ops w) s.init w
def startData (n : Nat) := 312*s.wait n

theorem neutral (n : Nat) (b : Register) : (s.hold n).foldl applyTo b=b := by
  unfold hold
  induction s.wait n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih

variable (w : Word)

theorem compiled : (s.ops w).foldl ForwardLoom.Switch.act s.init=
    (s.commands w).foldl applyTo s.init := by
  rw [ops,ForwardLoom.Switch.effect,List.foldl_append,neutral]

theorem letters : (s.ops w).length=4*(s.wait w.length+(s.commands w).length) := by
  rw [ops,ForwardLoom.Switch.length,List.length_append,hold,List.length_replicate]

theorem installed : s.code.row w=(s.clock w).x := Couple.installed ..

theorem loaded : (s.clock w).Loaded p.prog := Couple.loaded ..

theorem launched : (s.clock w).E=launch 0 w := rfl

theorem running (n : Nat) (i : Int) :
    (s.clock w).row n i=run (s.code.row w) (period p*n) (i+↑(period p*n:Nat)) := by
  rw [installed];rfl

theorem detected :
    Halts next p.marked (initial p.prog w) ↔ alarm.eventually (s.code.row w) := by
  rw [code,Couple.detector,s.compiled,s.complete]

theorem answer : alarm.eventually (s.code.row w) ↔
    ∃ i,(s.clock w).RawReport (Fast.shape p.prog) p.mark.val i 0 :=
  (s.detected w).symm.trans ((s.clock w).rawObserver (p:=p) (s.loaded w) (s.launched w))

theorem earliest (h : Halts next p.marked (initial p.prog w)) :
    first (s.code.row w) (s.message w) := by
  rw [code,Couple.encoded]
  have a := (s.compiled w).trans ((s.complete w).mp h)
  have e := (ForwardLoom.Switch.Couple.report _ _ (Couple.upper p.prog (s.ops w) w)).1 a
  rw [s.letters,show 5434*(4*(s.wait w.length+(s.commands w).length))+16=s.message w by
    unfold message;omega] at e
  exact e

theorem positive (n : Nat) : 0<s.wait n :=
  Nat.mul_pos (Focus.Path.seed p.prog).positive (Nat.two_pow_pos _)

theorem delay (i : Nat) (e : i≤s.bound w.length) :
    stamp p w i<s.startData w.length ∧ s.startData w.length<s.message w := by
  have a : stamp p w i≤s.wait w.length := bounded p w _ _ e
  have h := s.positive w.length
  unfold startData message
  omega

theorem neutralAt :
    let i := ForwardLoom.Toggle.atSite (ForwardLoom.Switch.front
      (ForwardLoom.Switch.coast (s.ops w).length) (build (s.commands w)))
    let y := run (s.code.row w) (s.startData w.length)
    y (i+4)=decide (s.init=.first) ∧ y (i+2)=decide (s.init=.third) := by
  have a := ForwardLoom.Switch.observe (s.hold w.length) (s.commands w)
    (ForwardLoom.Switch.Couple.ready _ s.init (Couple.upper p.prog (s.ops w) w))
  rw [s.neutral,show (s.hold w.length).length=s.wait w.length from List.length_replicate] at a
  rw [code,Couple.encoded]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple.Scheme
