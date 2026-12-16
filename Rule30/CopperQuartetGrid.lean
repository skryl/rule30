import Rule30.CopperUnisonResult
import Rule30.TrackSyncStride

/-! Two bisections of an antiperiodic trace realize a nonlinear truth table on any pair of distinct earlier dyadic spacings. No monotonicity or exhaustive phase search. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

/-- Each endpoint pair differs. The lower left value need not be zero. -/
def cross (f : Nat → Bool) (d s t : Nat) :=
  Unison.bisect (fun j => f t ^^ f j) d s t

theorem crossed (f : Nat → Bool) (d s t : Nat) (h : f t≠f (t+d*2^s)) :
    let x := cross f d s t
    f x≠f (x+d) := by
  have a : (f t ^^ f t)=false := by simp
  have b : (f t ^^ f (t+d*2^s))=true := by
    rw [Bool.eq_not_of_ne h];simp
  obtain ⟨_,_,u,v⟩ := Unison.splitRise (fun j => f t ^^ f j) d s t a b
  dsimp only at *
  intro e
  unfold cross at e
  rw [e] at u
  exact Bool.false_ne_true (u.symm.trans v)

structure Grid where
  k : Nat
  r : Nat
  s : Nat
  lt : r<s
  room : s≤k

namespace Grid
variable (g : Grid)
def u := 2^g.r
def v := 2^g.s
def D := 2^(g.k+1)
def Anti (f : Nat → Bool) := ∀t,f (t+g.D)=(!f t)

theorem twice : g.D=2^g.k+2^g.k := by rw [D,Nat.pow_succ];omega
theorem first : g.u*2^(g.k-g.r)=2^g.k := by
  rw [u,←Nat.pow_add,Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt g.lt) g.room)]
theorem second : g.v*2^(g.k-g.s)=2^g.k := by
  rw [v,←Nat.pow_add,Nat.add_sub_of_le g.room]

def left (f : Nat → Bool) :=
  cross (fun i => f i ^^ f (i+2^g.k)) g.u (g.k-g.r) 0

def base (f : Nat → Bool) :=
  cross (fun i => f i ^^ f (i+g.u)) g.v (g.k-g.s) (g.left f)

variable {g} {f : Nat → Bool}

private theorem opposite (a b : Bool) : (a ^^ b)≠(b ^^ !a) := by cases a <;> cases b <;> decide
private theorem square (a b c d : Bool) : (a ^^ c)≠(b ^^ d) → (a ^^ b)≠(c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem tilt (h : g.Anti f) :
    let p := g.left f
    (f p ^^ f (p+g.u)) ≠ (f (p+2^g.k) ^^ f (p+2^g.k+g.u)) := by
  have t : (f 0 ^^ f (0+2^g.k))≠
      (f (0+g.u*2^(g.k-g.r)) ^^ f (0+g.u*2^(g.k-g.r)+2^g.k)) := by
    rw [g.first,Nat.add_assoc,←g.twice,h 0]
    exact opposite _ _
  have a := crossed (fun i => f i ^^ f (i+2^g.k)) g.u (g.k-g.r) 0 t
  dsimp only [left] at *
  rw [Nat.add_right_comm _ _ g.u]
  exact square _ _ _ _ a

theorem nonlinear (h : g.Anti f) :
    let z := g.base f
    (f z ^^ f (z+g.u))≠(f (z+g.v) ^^ f (z+g.v+g.u)) := by
  refine crossed (fun i => f i ^^ f (i+g.u)) g.v (g.k-g.s) (g.left f) ?_
  rw [g.second]
  exact tilt h

end Grid

end Rule30.Copper.Quartet
