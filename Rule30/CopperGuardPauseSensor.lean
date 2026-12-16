import Rule30.CopperGuardPauseClock

/-!
The finite machine receives a neighborhood and a separate bit
announcing whether this tick was a hold. While comparing blocks,
a temporary bit records any visit to an accepting state. It is
a proof device and does not change the machine transitions.
-/
namespace Rule30.Copper.GuardPause
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false
open GuardRail (view shift base Next Often Run states promote)

variable {m : Nat}

structure SensorBox (m : Nat) where
  init : Word → Fin m
  feed : Bool → Row → Fin m → Fin m
  yes : Fin m → Bool

abbrev PairState (m : Nat) := Fin m × Bool
def capacity (m : Nat) : Bound (PairState m) (2*m) where
  code x := 2*x.1.val+x.2.toNat
  bound x := by cases x with | mk a b => cases b <;> simp [Bool.toNat] <;> omega
  unique x y := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨i,j⟩
    cases b <;> cases j <;> simp [Bool.toNat] <;> intro h <;>
      first | exact Fin.ext (by omega) | omega

variable (p : Program) (d : SensorBox m) (w : Word)
def Radius (r : Nat) := ∀b x y,(∀i : Int,-↑r≤i → i≤↑r → x i=y i) →
  d.feed b x=d.feed b y
def update (b : Bool) (x : Row) (s : PairState m) :=
  (d.feed b x s.1,s.2 || d.yes s.1)
def drive : Drive (PairState m) := fun t =>
  update d (hold p t) (view p ((Queue.code p).row w) t)
def runBox : Run m
  | 0 => d.init w
  | t+1 => d.feed (hold p t) (view p ((Queue.code p).row w) t) (runBox t)
def segment (a n : Nat) := walk (fun u => drive p d w (a+u)) (runBox p d w a,false) n

theorem segmentEnd (a n : Nat) :
    (segment p d w a n).1=runBox p d w (a+n) ∧
    ((segment p d w a n).2=true ↔ ∃t,a≤t ∧ t<a+n ∧ d.yes (runBox p d w t)=true) := by
  induction n with
  | zero => simp [segment,walk];intros;omega
  | succ n ih =>
    have h : segment p d w a (n+1)=drive p d w (a+n) (segment p d w a n) := rfl
    rw [h,drive,update,ih.1,←Nat.add_assoc,runBox]
    simp only [true_and,Bool.or_eq_true,ih.2]
    constructor
    · rintro (⟨t,g,b,z⟩|e)
      · exact ⟨t,g,by omega,z⟩
      exact ⟨a+n,by omega,by omega,e⟩
    rintro ⟨t,g,b,z⟩
    rcases Nat.lt_or_eq_of_le (show t≤a+n by omega) with u|rfl
    · exact Or.inl ⟨t,g,u,z⟩
    exact Or.inr z

end Rule30.Copper.GuardPause
