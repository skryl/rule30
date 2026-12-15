import Rule30.OneRecord

/-! A raw one takes a single strict record, a zero or the end
requires two. The distinction comes from the actual contact times
modulo seven. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (launch)
open ForwardTandem (opening residue)
open Pulse (Word)
open Plan (Target)

theorem residue_clock (n k : Nat) : phase (2^(3*n+k))=phase (2^k) :=
  Fin.ext (residue n k)

theorem plain (n : Nat) : phase (2^(3*n))=phase 1 := residue_clock n 0

variable {p : Target}

theorem atLaunch (a : Code p) (b : Bool) (n : Nat) (w : Word) :
    Route (date p (launch (3*n) w)) (beginRead a b (launch (3*n) w))
      (now p n w+1) (launched (record a b (phase 1)) (gap p.prog (opening n w))) := by
  have e : launch (3*n) w=2^(3*n)*(2*Queue.signals w+1) := by
    rw [Queue.formula,Queue.signals,Queue.twice]
  have f := hop a b e
  rw [plain] at f
  exact f

theorem highHead (a : Code p) (n : Nat) (w : Word) :
    Route (now p n (true::w)+1) (reading a (opening n (true::w)))
      (now p (n+1) w+1) (launched (onOne a) (gap p.prog (opening (n+1) w))) := by
  have e : opening n (true::w)=launch (3*(n+1)) w := by
    rw [opening,show 2^(3*n)=Queue.skip (3*n) true from rfl,Queue.pop,Nat.mul_succ]
  rw [now,e]
  exact atLaunch a false (n+1) w

theorem lowHead (a : Code p) (n : Nat) (w : Word) :
    Route (now p n (false::w)+1) (reading a (opening n (false::w)))
      (now p (n+1) w+1) (reading (a.step []) (opening (n+1) w)) := by
  have h := hop a false (Queue.pause (3*n) w)
  have e : launch (3*n) (false::w)+2^(3*n)+2^(3*n+1)=launch (3*(n+1)) w := by
    rw [Nat.add_assoc,Nat.mul_succ]
    exact Queue.pop _ false _
  rw [e,residue_clock] at h
  exact h.trans (atLaunch a true (n+1) w)

theorem vacant (a : Code p) (n : Nat) :
    ∃ t d, now p n []+1<t ∧ Route (now p n []+1) (reading a (opening n []))
      t ⟨.dead,d⟩ := by
  have e (k : Nat) : (2:Nat)^k=2^k*(2*0+1) := by simp
  have f := hop a false (e (3*n+1))
  have g := hop a true (e (3*n+1+1))
  rw [Queue.repeated,residue_clock] at f
  rw [Queue.repeated,residue_clock n 2] at g
  rw [now,opening,Queue.vacant,Queue.repeated]
  refine ⟨_,_,?_,f.trans g⟩
  have l : 2^(3*n+1)<(2:Nat)^(3*n+1+1+1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
  exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left l
    (by have := min_unit p.prog;omega))

end Rule30.One
