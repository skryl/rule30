import Rule30.TideWatchFilter
import Rule30.TideWatchSource
import Rule30.FlareTidepoolGuard

/-! Compare a sequence of literal on-row interventions to the
packed, stationary computation. Offsets are measured from site 6. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick)
open Rule30.TideKernel.Cursor (drive)

abbrev Plan := Nat → Option Nat

def outside (p : Plan) := ∀ n i,p n=some i → 13≤i

def flip (x : Row) (a : Option Nat) : Row :=
  match a with
  | none => x
  | some j => fun i => if i=6+↑j then !(x i) else x i

def mask (z : Nat) : Option Nat → Nat
  | none => z
  | some j => z ^^^ 2^j

def path (x : Row) (p : Plan) : Nat → Row
  | 0 => x
  | t+1 => flip (Rule30.step (path x p t)) (p (t+1))

def word (z : Nat) (p : Plan) : Nat → Nat
  | 0 => z
  | t+1 => mask (Rule30.TideKernel.Watch.tick t (word z p t)) (p (t+1))

def sensor (x : Row) (p : Plan) (t : Nat) := path x p t 6

theorem natural (x : Row) (p : Plan) (g : ∀n,p n=none) (t : Nat) :
    path x p t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path,g,flip,ih,run]

theorem earlier (x : Row) (p : Plan) (g : ∀n,n≤t → p n=none) :
    path x p t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path,g _ (by omega),flip,ih (fun n e => g n (by omega)),run]

theorem safe (b : Bool) (p : Plan) (g : outside p) (t : Nat) :
    Guard (fun i => (seed b).testBit (i.toNat+2)) t (path (row b) p t) := by
  induction t with
  | zero => exact guard _
  | succ t ih =>
    rw [path]
    cases e : p (t+1) with
    | none => exact ih.advance 1
    | some i =>
      have l := g _ _ e
      exact (ih.advance 1).toggle (a:=6+↑i) (by omega)

theorem switched (h : TapeLane x n) (a : Option Nat) :
    TapeLane (flip x a) (mask n a) := by
  cases a with
  | none => exact h
  | some j =>
    intro k
    rw [flip,mask,Nat.testBit_xor,Nat.testBit_two_pow]
    dsimp only
    rw [h]
    by_cases v : j=k
    · subst k;simp
    rw [if_neg (by omega),decide_eq_false v,Bool.xor_false]

theorem packed (b : Bool) (p : Plan) (g : outside p) (t : Nat) :
    TapeLane (path (row b) p t) (word (seed b) p t) := by
  induction t with
  | zero => exact lane b
  | succ t ih =>
    rw [path,word]
    apply switched
    have q := ih.forward
    have l := (safe b p g t).quiet 0 5 (.inl (by decide))
    change path (row b) p t 5=run (row b) t 5 at l
    have v : ∀r : Fin 11,((Tidepool.low r.val).testBit 5).toNat=
        (if r.val=0 ∨ r.val=9 then 0 else 1) := by decide
    have s : (Tidepool.drive t).toNat=Rule30.TideKernel.Cursor.drive t := v ⟨t%11,by omega⟩
    rw [l,neighborhood (known b),s] at q
    exact q

theorem output (b : Bool) (p : Plan) (g : outside p) (t : Nat) :
    sensor (row b) p t=(word (seed b) p t).testBit 0 :=
  packed b p g t 0

theorem stable (b : Bool) (p : Plan) (g : outside p) (h : mode d (word (seed b) p d)=true)
    (far : ∀n i,d<n → p n=some i → 36≤i) (l : d≤t) :
    sensor (row b) p t=tone t := by
  rw [output b p g t]
  apply Rule30.TideKernel.Watch.read
  induction t with
  | zero => rw [show d=0 by omega] at h;exact h
  | succ t ih =>
    by_cases e : d=t+1
    · rwa [←e]
    have a := Rule30.TideKernel.Watch.advance (ih (by omega))
    rw [word]
    cases q : p (t+1) with
    | none => exact a
    | some i =>
      have w := far _ _ (by omega) q
      rw [mask]
      refine (Rule30.TideKernel.Watch.same ?_ _).trans a
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow]
      by_cases m : j<36
      · rw [decide_eq_false (by omega : i≠j),Bool.xor_false]
      rw [decide_eq_false m,Bool.false_and,Bool.false_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
