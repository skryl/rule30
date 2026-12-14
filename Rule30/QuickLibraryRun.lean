import Rule30.QuickLibraryMux
import Rule30.QuickMixerRun

/-!
The inputs are prepared once. At every eight-tick return during
the requested delay, the same stationary pair is present. The
selected truth table then supplies the live mixer register.
-/
namespace Rule30.Quick.Seven.Library
open Decade (Rail packed)
open FiniteDriver (Machine)

def stored (z : Row) (a b : Bool) := z 14=(!a) ∧ z (if a then 10 else 17)=b

private theorem delayRead (n k : Nat) (l : k≤n) (a b : Bool) {x : Nat}
    (h : Fits x (slot (!a) b)) (r : Rail) :
    stored (run (packed ((times hold (2*n)).machine.run r) x) (8*k)) a b := by
  induction k generalizing n x with
  | zero =>
    rw [Nat.mul_zero,Rule30.run]
    have y := read h ((times hold (2*n)).machine.run r)
    cases a <;> exact y
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      let q := (times hold (2*n)).machine.run r
      have a1 := staying 2 (!a) b
      rw [show flip 2 b=b by exact pair 1 b] at a1
      obtain ⟨_,y,t,w⟩ := a1 q h
      have e : (times hold (2*(n+1))).machine.run r=(times hold 2).machine.run q := by
        rw [Nat.mul_succ,times,times,Wire.thenDo,Wire.thenDo,Machine.combine,Machine.combine]
        change hold.machine.run (hold.machine.run q)=
          (hold.thenDo (hold.thenDo empty)).machine.run q
        rw [Wire.thenDo,Wire.thenDo,Machine.combine,Machine.combine];rfl
      rw [e,show 8*(k+1)=(times hold 2).time+8*k by
        rw [length,show hold.time=4 by rfl];omega,run_add,w]
      exact ih n (by omega) t

def program (n : Nat) (f : Fin 16) :=
  load.thenDo ((times hold (2*n)).thenDo (board (matrix f)))

def init (n : Nat) (f : Fin 16) (a b : Bool) (x : Nat) (r : Rail) :=
  packed ((program n f).machine.run r) (payload a b x)

def time (n : Nat) := 144+8*n

structure Result (z : Row) (n : Nat) (f : Fin 16) (a b : Bool) (r : Rail) : Prop where
  silent : Quiet z (time n)
  bank : ∀ k, k≤n → stored (run z (41+8*k)) a b
  live : Mixer.Ready r (run z (time n))
  out : run z (time n) 7=logic f a b
  copy : run z (time n) 9=logic f a b

theorem transfer (n : Nat) (f : Fin 16) (a b : Bool) (x : Nat) (r : Rail) :
    Result (init n f a b x r) n f a b r := by
  let q := (board (matrix f)).machine.run r
  let p := (times hold (2*n)).machine.run q
  let z := init n f a b x r
  obtain ⟨l,y,t,w⟩ := loaded a b x p
  have u : z=packed (load.machine.run p) (payload a b x) := by
    simp only [z,init,program,Wire.thenDo,Machine.combine,p,q]
  have s : Quiet z 41 := by rw [u];exact l
  have y0 : run z 41=packed p y := by rw [u];exact w
  have h := staying (2*n) (!a) b
  rw [pair] at h
  obtain ⟨e,j,g,o⟩ := (h.trans (evaluate f a b)) r t
  simp only [Wire.thenDo,Machine.combine,length,duration] at e o
  have dn : time n=41+(hold.time*(2*n)+103) := by
    rw [time,show hold.time=4 by rfl];omega
  have d : run z (time n)=packed r j := by rw [dn,run_add,y0];exact o
  have ok := target_ok g
  refine ⟨?_,?_,⟨_,_,ok,d⟩,?_,?_⟩
  · intro k v
    change ¬(Mixer.mark false).fires (run z k)
    by_cases k1 : k<41
    · exact s _ k1
    rw [show k=41+(k-41) by omega,run_add,y0]
    exact e _ (by omega)
  · intro k v
    change stored (run z (41+8*k)) _ _
    rw [run_add,y0]
    exact delayRead n k v a b t q
  · change run z (time n) 7=_
    rw [d]
    exact (Mixer.stored ok).1
  · change run z (time n) 9=_
    rw [d]
    exact (Mixer.stored ok).2

end Rule30.Quick.Seven.Library
