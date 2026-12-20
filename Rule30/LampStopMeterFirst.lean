import Rule30.LampStopMeterClock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

/-!
A completed register sends its data bit and full, unbounded pulse delay
to a stationary observer on the ordinary repeating output field. The
first changed sample is exact. No cutoff on the integer is needed.
-/

namespace Field.Machine.Finite.Beacon
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def due (k i : Nat) (c : Bool) := 12+6*k+30*i+10*c.toNat
def answer (k i : Nat) (c : Bool) (t : Nat) :=
  beat k t ^^ decide (t=due k i c)

private def fresh (u : Trace) (t : Nat) := u[t]?.getD cold

private def front (u : Trace) : Nat → Nat
  | 0 => 0xf8ba8f8ba8
  | t+1 => Repeat.nextBits (fresh u t) (front u t)

variable {x : Tape} {n i : Nat} {c : Bool} {u : Trace}

private theorem forced (h : Future x n u) (t : Nat) (l : t<u.length) :
    state (push (steps x t)) n=fresh u t := by
  induction t generalizing x u with
  | zero =>
    cases u with
    | nil => simp at l
    | cons p u => exact (future_cons.mp h).1
  | succ t ih =>
    cases u with
    | nil => simp at l
    | cons p u =>
      rw [show t+1=1+t by omega,steps_add,show 1+t=t+1 by omega]
      exact ih (future_cons.mp h).2 (by simp at l;exact l)

private theorem traced (h : Future x n u) (d : drop x n=Ripple.tail)
    (t r : Nat) (b : r<40) (l : 2*t≤r+2*u.length) :
    drop (steps x t) n r=(front u t).testBit r := by
  induction t generalizing r with
  | zero =>
    change drop x n r=_
    rw [d]
    have g : ∀j : Fin 40,Ripple.tail j=(0xf8ba8f8ba8:Nat).testBit j := by decide +kernel
    exact g ⟨r,b⟩
  | succ t ih =>
    rw [front,←Repeat.next_ok]
    have p := Repeat.before (steps x t) n 1
    change drop (steps x (t+1)) n=
      fill (state (push (steps x t)) n) (drop (steps x t) n) at p
    rw [p]
    by_cases a : t<u.length
    · rw [forced h _ a]
      exact fillLocal (n:=40) (fun j hj => ih j hj (by omega)) _ r b
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤r by omega)
    rw [Nat.add_comm 2 j,fill,fill,push,push,
      ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

private theorem edge (h : State x n 0 c) (k t : Nat)
    (l : t≤due k 0 c) (a : k<2 ∨ t<12) :
    steps x t (n+4*k+t)=answer k 0 c t := by
  by_cases b : t≤4*k
  · have e : t≠due k 0 c := by unfold due; omega
    rw [cone h.tail _ _ b,phase,answer,decide_eq_false e,Bool.xor_false]
  have q : k≤2 ∧ t<29 ∧ 4*k+t<40 ∧ 2*t≤4*k+t+2*(terminal c).length := by
    cases c <;> unfold due at l <;> simp only [Bool.toNat_true,Bool.toNat_false] at l
    · rw [show (terminal false).length=7 by rfl]
      omega
    · rw [show (terminal true).length=12 by rfl]
      omega
  have cert : ∀ s : Bool, ∀r : Fin 3, ∀v : Fin 29,
      v.val≤due r 0 s → (r.val<2 ∨ v.val<12) →
      (front (terminal s) v).testBit (4*r+v.val)=answer r 0 s v := by
    decide +kernel
  have f : Future x n (terminal c) := h.mark.future
  rw [Nat.add_assoc]
  exact (traced f h.tail t (4*k+t) q.2.2.1 q.2.2.2).trans
    (cert c ⟨k,by omega⟩ ⟨t,by omega⟩ l a)

private theorem ontime (hn : 2≤n) (h : State x n 0 c) (k t : Nat) (l : t≤due k 0 c) :
    steps x t (n+4*k+t)=answer k 0 c t := by
  induction k using Nat.strongRecOn generalizing x n t with
  | ind k ih =>
    by_cases a : k<2 ∨ t<12
    · exact edge h k t l a
    have b := output hn h
    have e := ih (k-2) (by omega) (by omega) b (t-12) (by unfold due at *; omega)
    rw [←steps_add,show 12+(t-12)=t by omega,
      show n+20+4*(k-2)+(t-12)=n+4*k+t by omega] at e
    rw [e,answer,answer,beat,beat,
      show (t-12+24*(k-2))%30=(t+24*k)%30 by omega]
    simp [show t-12=due (k-2) 0 c ↔ t=due k 0 c by unfold due;omega]

theorem reached (hn : 2≤n) (h : State x n i c)
    (k t : Nat) (a : 3≤k) (l : t≤due k i c) :
    steps x t (n+4*k+t)=answer k i c t := by
  induction i generalizing x k t with
  | zero => exact ontime hn h k t l
  | succ i ih =>
    by_cases b : t<12
    · have e : t≠due k (i+1) c := by unfold due;omega
      rw [cone h.tail _ _ (by omega),phase,answer,decide_eq_false e,Bool.xor_false]
    have y := h.count
    rw [Nat.add_comm i 1] at y
    have f := y.split
    have s : State (steps x 12) n i c := by
      refine ⟨f.2,?_,f.1.stock h.tail Ripple.stable⟩
      rw [←steps_add,show 12+12*i=12*(i+1) by omega]
      exact h.mark
    have g := ih s (k+3) (t-12) (by omega) (by unfold due at *;omega)
    rw [←steps_add,show 12+(t-12)=t by omega,
      show n+4*(k+3)+(t-12)=n+4*k+t by omega] at g
    rw [g,answer,answer,beat,beat,
      show (t-12+24*(k+3))%30=(t+24*k)%30 by omega]
    simp [show t-12=due (k+3) i c ↔ t=due k (i+1) c by unfold due;omega]

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
