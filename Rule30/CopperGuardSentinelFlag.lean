import Rule30.CopperGuardSentinelRuntime

/-!
The two observations are ordinary cells on the same ray. The
first date is strictly earlier and fixed from initial age and
command number alone. The second is the genuine command launch.
Only the optional single-bit version uses a choice of polarity.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program halted)
open Pulse (Word)
open Queue.Flare.Focus.Path (live state)

variable (p : Program) (w : Word)

def reference (i : Nat) := prior (carrier p w) (key p w i)
def oriented (i u : Nat) := u+adjustment (carrier p w) (key p w i)
def report (i u : Nat) := bit p w i u=bit p w i (reference p w i)

theorem startAge (i : Nat) : (carrier p w).E≤2^key p w i :=
  entryBound (program p) (guard w) (2*i)

theorem earlier (i : Nat) (e : live p w i) :
    whenAt p w (reference p w i)<whenAt p w (strobe p w i) :=
  Nat.mul_lt_mul_of_pos_left (before (startAge p w i) (date p w i e)) (Nat.two_pow_pos _)

theorem atLaunch (i : Nat) (e : live p w i) :
    report p w i (strobe p w i) ↔ halted (state p w i) := by
  rw [report,read,read]
  exact (pair (startAge p w i) (date p w i e)).1

theorem orientedBit (i : Nat) (e : live p w i) :
    bit p w i (oriented p w i (strobe p w i))=valid (state p w i).tape := by
  rw [read]
  exact raw (startAge p w i) (date p w i e)

theorem inCommand (i : Nat) (e : live p w (i+1)) :
    let u := strobe p w i
    let j := key p w i
    let v := (socket p w).strobe (input p w) (j+1)
    u≤oriented p w i u ∧ oriented p w i u<v ∧ u+2^(j+1)<v := by
  dsimp only
  rw [duration p w i e]
  have a := short (carrier p w) (key p w i)
  unfold oriented
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (key p w i)
  omega

theorem changedRay (i : Nat) (e : live p w i) :
    let u := strobe p w i
    let a := reference p w i
    let j := ray p w i
    let x := seed p w
    let t := whenAt p w u
    let r := whenAt p w a
    r<t ∧ (run x r (j+↑r)=run x t (j+↑t) ↔ halted (state p w i)) ∧
      (run x (whenAt p w (oriented p w i u))
        (j+↑(whenAt p w (oriented p w i u)))=false ↔ halted (state p w i)) := by
  refine ⟨earlier p w i e,eq_comm.trans (atLaunch p w i e),?_⟩
  change bit p w i (oriented p w i (strobe p w i))=false ↔ _
  rw [orientedBit p w i e,valid,halted]
  simp

theorem recurs (i : Nat) (e : live p w (i+1)) :
    let k := key p w i
    let u := strobe p w i
    let j := ray p w i
    (∀ r<24,GuardFork.Active (program p) (guard w) (k+r)) ∧
    run (seed p w) (whenAt p w u) (j+↑(whenAt p w u))≠
      run (seed p w) (whenAt p w (reference p w i)) (j+↑(whenAt p w (reference p w i))) ∧
    bit p w i (oriented p w i u)=true ∧
    oriented p w i u<(socket p w).strobe (input p w) (k+1) := by
  have h : live p w i := fun r a => e r (by omega)
  have a := e i (Nat.lt_succ_self i)
  refine ⟨block p w i e,mt (atLaunch p w i h).mp a,?_,(inCommand p w i e).2.1⟩
  rw [orientedBit p w i h,valid]
  exact decide_eq_true (show (state p w i).tape≠[] from a)

end Rule30.Copper.GuardSentinel
