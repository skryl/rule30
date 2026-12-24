import Rule30.QueueDialRippleFilter

/-! A station stores its last four actual arrivals. The histories are
updated on ordinary ticks by a causal recurrence. Between arrivals
the four slots do not change. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

structure Past where
  first : Light
  second : Light
  third : Light
  fourth : Light

def history (f : Stream) : Nat → Past
  | 0 => ⟨none,none,none,none⟩
  | t+1 =>
    let h := history f t
    match f t with
    | none => h
    | some c => ⟨some c,h.first,h.second,h.third⟩

def date (q a : Nat) := q+6*(2^q*a)

def valid (q : Nat) (f : Stream) :=
  ∀t c,f t=some c ↔ ∃a,0<a ∧ t=date q a ∧ label q a=some c

theorem advance (q a b : Nat) : date q (a+b)=date q a+6*(2^q*b) := by
  rw [date,date,Nat.mul_add];omega

theorem order (q a b : Nat) : date q a<date q b ↔ a<b := by
  unfold date
  constructor
  · exact fun h => Nat.lt_of_mul_lt_mul_left (by omega : 2^q*a<2^q*b)
  intro h
  have := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos q)
  omega

theorem sameDate (q a b : Nat) : date q a=date q b ↔ a=b := by
  have := order q a b;have := order q b a;omega

theorem inputOK : valid 0 (input root) := by
  intro t c;rw [arrival];simp only [date,label,Nat.pow_zero,Nat.one_mul,Nat.zero_add]

theorem stable (f : Stream) (a b : Nat) (g : a≤b)
    (l : ∀t,a≤t → t<b → f t=none) : history f b=history f a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    rw [history,l _ (by omega) (by omega)]
    exact ih (by omega) (fun t u v => l t u (by omega))

variable {q : Nat} {f : Stream} (g : valid q f)
include g

theorem current (a : Nat) : f (date q a)=label q a := by
  cases a with
  | zero =>
    rw [blank]
    cases h : f (date q 0) with
    | none => rfl
    | some c =>
      obtain ⟨i,l,y,_⟩ := (g _ _).mp h
      rw [sameDate] at y;omega
  | succ a =>
    obtain ⟨c,h⟩ := present (2^q*(a+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
    rw [show label q (a+1)=some c from h]
    exact (g _ _).mpr ⟨a+1,by omega,rfl,h⟩

theorem early (t : Nat) (h : t<date q 1) : f t=none := by
  cases y : f t with
  | none => rfl
  | some c =>
    obtain ⟨i,l,rfl,_⟩ := (g _ _).mp y
    rw [order] at h;omega

theorem between (a t : Nat) (h : date q a<t) (l : t<date q (a+1)) : f t=none := by
  cases y : f t with
  | none => rfl
  | some c =>
    obtain ⟨i,z,rfl,_⟩ := (g _ _).mp y
    rw [order] at h l;omega

theorem memory (a : Nat) :
    history f (date q a)=⟨label q (a-1),label q (a-2),label q (a-3),label q (a-4)⟩ := by
  induction a with
  | zero =>
    have h := (order q 0 1).mpr (by decide)
    rw [stable f 0 _ (by omega) (fun t _ l => early g t (by omega))]
    simp [history,blank]
  | succ a ih =>
    have l := (order q a (a+1)).mpr (by omega)
    rw [stable f (date q a+1) _ (by omega) (fun t h y => between g a t (by omega) y),
      history,current g,ih]
    cases a with
    | zero => simp [blank]
    | succ a =>
      obtain ⟨c,h⟩ := present (2^q*(a+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
      rw [show label q (a+1)=some c from h]
      rw [show a+1+1-1=a+1 by omega,show label q (a+1)=some c from h]
      rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
