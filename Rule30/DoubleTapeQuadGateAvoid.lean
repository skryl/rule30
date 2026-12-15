import Rule30.DoubleTapeQuadGateRelay

/-!
A disturbed X borrow in state 0 or 3 cannot trigger the probe
for state 2, even while the Y bank is issuing and returning.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
open Arithmetic Two.Feedback
open Five.PairLatch (value)
set_option Elab.async false

def Avoid (u : Job) (i : Nat) (q : State) :=
  q≠2 ∧ (i≤u.x.n → q=0 ∨ q=3)

variable {u : Job} {q : State} {x : Row} {i : Nat}

theorem low (h : u.y.amount=1) : value (u.y.bytes 0).bits=1 := by
  have v := prior u.y .relay 2 (result h) (by decide : 0<1) (by unfold Arithmetic.Bank.n;omega)
  rw [u.y.step,Arithmetic.Bank.mode,if_pos rfl,Fin.ext_iff,Arithmetic.Byte.relay] at v
  have a : u.y.state .relay 2 0=2 := rfl
  rw [a,show (2:State).val=2 by rfl] at v
  omega

theorem Avoid.step (a : Avoid u i q) (b : u.y.amount=1) (pos : 0<i) :
    Avoid u (i+1) ((u.script i).next q) := by
  have next : Avoid u (i+1) q := ⟨a.1,fun h => a.2 (by omega)⟩
  have full : Avoid u (i+1) 3 := ⟨by decide,fun _ => Or.inr rfl⟩
  rw [Job.script]
  by_cases l : i<u.x.n
  · rw [if_pos l,Arithmetic.Bank.script,Arithmetic.Byte.apply_loop,
      Arithmetic.Bank.mode,if_neg (by omega),Arithmetic.Byte.high]
    split <;> assumption
  rw [if_neg l,Arithmetic.Bank.script,Arithmetic.Byte.apply_loop,Arithmetic.Bank.mode]
  by_cases e : i=u.x.n
  · rw [e,Nat.sub_self,if_pos rfl,Avoid]
    refine ⟨?_,fun h => by omega⟩
    rw [Ne,Fin.ext_iff,Arithmetic.Byte.relay,low b]
    rcases a.2 (by omega) with rfl|rfl <;> decide
  rw [if_neg (by omega),Arithmetic.Byte.high]
  split <;> assumption

theorem silent_after (b : u.y.amount=1) (t : Nat) (pos : 0<i) (le : i≤u.n+1)
    (a : Avoid u i q) (h : (line u (ask 2)).Ready i x q) :
    ¬sensor.fires (run x t) := by
  have z : Uniform u.script := u.period
  have aux (m : Nat) (e : i+m=u.n+1) : ¬sensor.fires (run x t) := by
    clear le
    induction m generalizing i q t x with
    | zero =>
      have f : Ready 3 u.script (ask 2) (u.n+1) (u.n+1) x q := by
        rw [show i=u.n+1 by omega] at h
        exact h
      exact silent f.end f.2 (by decide) _
    | succ m ih =>
      have f : Ready 3 u.script (ask 2) (u.n+1) i x q := h
      have l : i<u.n+1 := by omega
      by_cases early : t<39140
      · intro hit
        exact a.1 (((f.read l (z.fits _) (by rw [z.step];exact early : t<period 3 u.script i)).mp
          hit).2.2)
      have w := (f.send l).2
      rw [z.step] at w
      rw [show t=39140+(t-39140) by omega,run_add]
      exact ih (t-39140) (by omega) (a.step b pos) w (by omega)
  exact aux (u.n+1-i) (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Gate
