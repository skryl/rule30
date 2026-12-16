import Rule30.CopperGuardLock

/-!
One of the two diagnostic flips delays the first armed heartbeat
loss by exactly one tick. This lemma examines a single stationary
column, including its entire history before the intervention.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)


variable {p : Program} {x : Row} {F : Film} {s t d D : Nat} {i : Int}

def Warm (p : Program) (F : Film) (u : Nat) := ∃k<11,F (u-span p+k) 0=true
def Bell (p : Program) (F : Film) (u : Nat) :=
  span p≤u ∧ Warm p F u ∧ F u 0≠F (u-11) 0
def First (p : Program) (F : Film) (u : Nat) :=
  Bell p F u ∧ ∀t<u,¬Bell p F t

structure Difference (x : Row) (F : Film) (u : Nat) : Prop where
  before : ∀t<u,F t 0=run x t 0
  now : F u 0≠run x u 0

theorem point (x : Row) (h : s≤D) (l : i+↑D=↑s) :
    Difference x (trial x s i) D := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have b : i+↑u=0 := by omega
  constructor
  · intro k a
    by_cases v : k<s
    · rw [trial,if_pos v]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt v)
    rw [later,run_add]
    exact earlier _ b (by omega)
  rw [later,run_add]
  exact contrast _ b

theorem Difference.closed (g : Difference x F D) (u : FirstAlarm p x D) :
    ∀t≤D,¬Bell p F t := by
  rintro t l ⟨a,⟨k,r,v⟩,b⟩
  have n : 22≤span p := by unfold span;omega
  rw [g.before _ (by omega)] at v
  rw [g.before (t-11) (by omega)] at b
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · rw [g.before t h] at b
    exact u.2 t h ⟨a,⟨k,r,v⟩,b⟩
  exact (show ∀a b c : Bool,a≠b → b≠c → a≠c → False by decide) _ _ _ g.now u.1.2.2 b

theorem Difference.shifted (g : Difference x F D) (u : FirstAlarm p x D)
    (v : Warm p (actual x) (D+1)) (b : F (D+1) 0≠run x (D+1-11) 0) :
    First p F (D+1) := by
  have n : 22≤span p := by unfold span;omega
  have z := u.1.1
  obtain ⟨k,r,y⟩ := v
  refine ⟨⟨by omega,⟨k,r,?_⟩,?_⟩,fun t l => g.closed u t (by omega)⟩
  · rw [g.before _ (by omega)]
    exact y
  rw [g.before (D+1-11) (by omega)]
  exact b

theorem choice (u : FirstAlarm p x D) (v : Warm p (actual x) (D+1))
    (f : run x s (i+1)=false) (l : s<D) (h : i+↑D=↑s) :
    ∃b : Nat,b≤1 ∧ First p (trial x (s+b) (i+↑b)) (D+1) := by
  have m : trial x s i (D+1) 0≠trial x (s+1) (i+1) (D+1) 0 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    exact nextBit f (by omega)
  by_cases e : trial x s i (D+1) 0=run x (D+1-11) 0
  · refine ⟨1,by decide,?_⟩
    rw [Int.natCast_one]
    exact (point _ l (by omega)).shifted u v (fun z => m (e.trans z.symm))
  refine ⟨0,by decide,?_⟩
  rw [Nat.add_zero,Int.natCast_zero,Int.add_zero]
  exact (point _ (Nat.le_of_lt l) h).shifted u v e

end Rule30.Copper.GuardLock
