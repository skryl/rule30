import Rule30.QueueDialGongCycle

/-! The path relation retains the moving release number and the occupied length. Its time arguments index observations and are never decoded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit

def path (p : CTS.Program) (q : Clock) (r : Nat) (w : Word) : Nat → Nat → Nat → Prop
  | 0,t,m => boot q r w t ∧ m=w.length
  | n+1,t,m => ∃u l d,path p q r w n u l ∧ action p q n (r+3*n) l (q.row u) d m ∧ t=u+d

def report (p : CTS.Program) (q : Clock) (r : Nat) (w : Word) (n : Nat) :=
  ∃t m,path p q r w n t m ∧ exposes q (r+3*n) (q.row t)=true

variable (p : CTS.Program) (q : Clock) (r : Nat) (w : Word)
def age (n : Nat) := release (r+3*n) (flow p w n)

theorem rises (n : Nat) (live : flow p w n≠[]) : age p r w n<age p r w (n+1) := by
  cases y : flow p w n with
  | nil => exact False.elim (live y)
  | cons b v =>
    have e := ForwardLoom.Spur.Walker.symbols p w n b v y
    have g := (waitGap (r+3*n) b v).1
    rw [age,age,e,y,Nat.mul_succ,←Nat.add_assoc]
    apply Nat.lt_of_lt_of_le (show release (r+3*n) (b::v)<release (r+3*n+3) v by omega)
    rw [release,release,Queue.append]
    exact Nat.mul_le_mul_left _ (by omega)

variable (z : q.P=1) (live : ∀i,flow p w i≠[])
include z live

theorem route (n t m : Nat) :
    path p q r w n t m ↔ t=age p r w n ∧ m=(flow p w n).length := by
  induction n generalizing t m with
  | zero => rw [path,startup q z];rfl
  | succ n ih =>
    obtain ⟨b,v,y⟩ : ∃b v,flow p w n=b::v := by
      cases e : flow p w n with
      | nil => exact False.elim (live n e)
      | cons b v => exact ⟨b,v,rfl⟩
    have advance (d k : Nat) :
        action p q n (r+3*n) (flow p w n).length (q.row (age p r w n)) d k ↔
          age p r w n+d=age p r w (n+1) ∧ k=(flow p w (n+1)).length := by
      rw [age,age,y,ForwardLoom.Spur.Walker.symbols p w n b v y,Nat.mul_succ,←Nat.add_assoc]
      exact cycle q z p _ _ b v d k
    rw [path]
    constructor
    · rintro ⟨u,l,d,g,f,h⟩
      obtain ⟨a,e⟩ := (ih _ _).mp g
      rw [a,e,advance] at f
      exact ⟨by omega,f.2⟩
    rintro ⟨a,e⟩
    obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (rises p r w n (live n)))
    exact ⟨_,_,d,(ih _ _).mpr ⟨rfl,rfl⟩,(advance ..).mpr ⟨h.symm,e⟩,a.trans h⟩

theorem hears (n : Nat) : report p q r w n ↔ (flow p w n).head?=some true := by
  have e : exposes q (r+3*n) (q.row (age p r w n))=true ↔
      (flow p w n).head?=some true := by
    rw [age]
    cases y : flow p w n with
    | nil => exact False.elim (live n y)
    | cons b v => rw [head];simp
  rw [←e]
  constructor
  · rintro ⟨t,m,g,h⟩
    rwa [((route p q r w z live ..).mp g).1] at h
  exact fun h => ⟨_,_,(route p q r w z live ..).mpr ⟨rfl,rfl⟩,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
