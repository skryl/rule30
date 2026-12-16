import Rule30.CopperGuardSentinelCut

/-!
For every fixed lower bound in the header-relative moving frame
there are two equal-length inputs with different halting behavior
and exactly identical observations at all ticks and all sites
above that bound. The first differing ray is known exactly.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (live state)
open GuardFork (zeros)

def trial (n : Nat) (b : Bool) := zeros n++[b]

theorem dropZero (n i : Nat) (b : Bool) :
    state echo (trial (n+1) b) (i+1)=state echo (trial n b) i := by
  rw [trial,zeros,List.replicate_succ,List.cons_append,state,iterateSource]
  have a (w : Word) : CTS.next (CTS.initial echo (false::w))=CTS.initial echo w := by
    simp [CTS.initial,CTS.next,echo]
  rw [a]
  rfl

theorem last (n : Nat) (b : Bool) : state echo (trial n b) n=CTS.initial echo [b] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dropZero,ih]

theorem fate (n : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial echo (trial n b)) ↔ b=false := by
  cases b
  · have h : CTS.halted (state echo (trial n false) (n+1)) := by
      rw [Queue.Flare.Focus.Path.successor,last]
      rfl
    exact iff_of_true ⟨_,h⟩ rfl
  apply iff_of_false _ (by decide)
  induction n with
  | zero => exact never
  | succ n ih =>
    rintro ⟨i,h⟩
    change CTS.halted (state echo (trial (n+1) true) i) at h
    cases i with
    | zero =>
      rw [trial,zeros,List.replicate_succ] at h
      exact List.cons_ne_nil _ _ (show false::_=[] from h)
    | succ i =>
      rw [dropZero] at h
      exact ih ⟨_,h⟩

theorem firstRay (n t : Nat) :
    Rightmost (strip echo (trial n true) t) (strip echo (trial n false) t)
      ((base echo).tap (32+48*n)) := by
  have h := separates (zeros n) t
  rw [cut,rank,zeros,List.length_replicate] at h
  exact h

theorem depthBound (j : Nat) : (base echo).tap j≤-(j:Int) := by
  induction j with
  | zero =>
    change (0:Int)-↑((base echo).distance 0)≤-(↑(0:Nat):Int)
    omega
  | succ j ih =>
    have : (base echo).tap (j+1)<(base echo).tap j := (base echo).decreasing (Nat.lt_succ_self j)
    omega

/-- Every ordinary tick, all sites from a fixed lower cut.
The coordinates are relative to the moving program header. -/
def view (z : Int) (w : Word) (t i : Nat) := strip echo w t (z+↑i)

theorem identical (z : Int) (n : Nat) (h : -(32+48*(n:Int))<z) :
    view z (trial n true)=view z (trial n false) := by
  funext t i
  exact (firstRay n t).2 _ (by have := depthBound (32+48*n);omega)

theorem blind (z : Int) (judge : Nat → (Nat → Nat → Bool) → Prop) :
    ¬∀ w : Word, judge w.length (view z w) ↔ Halts CTS.next CTS.halted (CTS.initial echo w) := by
  intro h
  let n := (-z).toNat
  have a := h (trial n false)
  have b := h (trial n true)
  have e : (trial n true).length=(trial n false).length := by simp [trial]
  rw [e,identical z n (by unfold n;omega),fate] at b
  exact Bool.noConfusion (b.mp (a.mpr ((fate n false).mpr rfl)))

end Rule30.Copper.GuardSentinel
