import Rule30.ForwardLoomSparkOffset

/-! The tap one rank beyond the data bit also tests exhaustion.
An empty launch is exactly a half period away from singleton zero.
Calibration with the constant-zero unary rule makes the tap high
precisely when the tape is empty. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)
open Rotor.Front.Pair.Compass.Pulse (Word)

def reset (c : Clock) (a : Nat) : Clock := { age c a with E := 0 }
def ref (c : Clock) (f : Rule) (n : Nat) := reset c (shift c f n)

def response (f : Rule) (i : Nat) : Word → Bool
  | [] => !(f i false)
  | b::_ => f i b

def empty : Rule := fun _ _ => false

def Ready (f : Rule) (c : Clock) (i : Nat) :=
  ∀ w, c.row (launch (3*i) w) (tap c i)=response f i w

def Local (f : Rule) (c : Clock) (i : Nat) :=
  ∀x w,c.parse x (3*i) w=true → x (tap c i)=response f i w

variable {c a : Clock} {f : Rule} {n i : Nat} {w : Word}

theorem vacant (i : Nat) (v : Word) : response empty i v=true ↔ v=[] := by
  cases v <;> simp [response,empty]

theorem placed (c : Clock) (f : Rule) (n j : Nat) :
    (ref c f n).tap j=c.tap j :=
  location c (shift c f n) j

theorem phase (c : Clock) (f : Rule) (n u : Nat) :
    (ref c f n).row u=c.row (shift c f n+u) :=
  aged c (shift c f n) u

theorem header {p : CTS.Program} (h : c.Loaded p) (f : Rule) (n : Nat) :
    (ref c f n).Loaded p :=
  Rotor.Front.Pair.Compass.Queue.Flare.Focus.agedLoaded c (shift c f n) h

theorem fitted (c : Clock) (f : Rule) (l : i<n) : Ready f (ref c f n) i := by
  intro v
  rw [phase,tap,placed]
  cases v with
  | nil =>
    have g := all c f n i l false
    rw [(dates i).2,←Nat.add_assoc,quarter] at g
    rw [response,←g,Bool.not_not]
    rfl
  | cons b v =>
    rw [Glass.apart,←Nat.add_assoc]
    rw [c.periodic _ _ _ _ (c.decreasing (by unfold rank;omega))]
    exact all c f n i l b

theorem min (i : Nat) (v : Word) : rank i<precision (3*i) v := by
  unfold rank precision
  omega

theorem Ready.localAt (h : Ready f c i) (e : Nat) : Local f (age c e) i := by
  intro x v g
  let j := precision (3*i) v
  let t := launch (3*i) v
  have p : c.tap j<tap c i := c.decreasing (min i v)
  have q : tap c i≤c.d := by unfold tap Clock.tap;omega
  have r := ((age c e).band ..).mp g
  rw [aged,location,show e+(age c e).offset t j=t+2^j*(e+1) from
    (age c e).offset_age t j] at r
  rw [show tap (age c e) i=tap c i from location ..,r _ p q,c.periodic _ _ _ _ p]
  exact h v

theorem Local.transport (h : Local f c i) (d : a.E=c.E)
    (u : ∀t,a.row t (tap a i)=c.row t (tap c i)) : Local f a i := by
  intro x v g
  let j := precision (3*i) v
  let t := launch (3*i) v
  have p : a.tap j<tap a i := a.decreasing (min i v)
  have q : tap a i≤a.d := by unfold tap Clock.tap;omega
  rw [((a.band ..).mp g) _ p q,u,show a.offset t j=c.offset t j by
    rw [Clock.offset,Clock.offset,d]]
  exact h _ v ((c.band ..).mpr (by intros;rfl))

theorem Local.fired (h : Local f c i) (d : c.E+n=launch (3*i) w) :
    c.row n (tap c i)=response f i w :=
  h _ _ ((c.parsed d ..).mpr ⟨rfl,rfl⟩)

theorem Local.physical (h : Local f c i) (d : c.E+n=launch (3*i) w) :
    run c.x (c.P*n) (tap c i+↑(c.P*n:Nat))=response f i w :=
  h.fired d

end Rule30.ForwardLoom.Spark
