import Rule30.RingChoiceWash

/-!
A fixed guard of length 5n+2 returns the first n carry states to cold,
whatever input precedes the guard. The alternating part erases unknown
states. The remaining bits are compiled from a known quiet tail.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3000000

def core (n : Nat) : Tape := fun i => decide (i<5*n ∧ (i+n)%2=1)
def fence (n : Nat) := 5*n+2
def guard (n : Nat) : Tape := fun i => steps (core n) n (2*n+i)

variable {x : Tape} {a n : Nat}

theorem alternating (n t i : Nat) (h : 2*t≤i) (l : i<5*n) :
    steps (core n) t i=decide ((i+n+t)%2=1) := by
  induction t generalizing i with
  | zero => simp [steps,core,l]
  | succ t ih =>
    obtain ⟨j,rfl⟩ : ∃ j,i=j+2 := ⟨i-2,by omega⟩
    rw [steps,push,ih _ (by omega) l,ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
    rcases show (j+n+t)%2=0 ∨ (j+n+t)%2=1 by omega with p|p
    · rw [decide_eq_false (by omega),decide_eq_true (by omega),decide_eq_false (by omega),
        decide_eq_true (by omega)];rfl
    rw [decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_true (by omega),
      decide_eq_false (by omega)];rfl

theorem leading (n : Nat) : stripe (steps (core n) n) (2*n) (3*n) := by
  intro i l
  rw [alternating _ _ _ (by omega) (by omega)]
  exact decide_eq_decide.mpr (by omega)

theorem quiet (n t i : Nat) (h : 5*n+2*t≤i) : steps (core n) t i=false := by
  induction t generalizing i with
  | zero => rw [steps,core,decide_eq_false (by omega)]
  | succ t ih =>
    obtain ⟨j,rfl⟩ : ∃ j,i=j+2 := ⟨i-2,by omega⟩
    rw [steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

def Guarded (x : Tape) (a n : Nat) := ∀ i<fence n, x (a+i)=guard n i

theorem Guarded.zeros (e : Guarded x a n) (t : Nat) (l : t≤n)
    (i : Nat) (p : 5*n≤i) (q : i<fence n) : passes x t (a+i)=false := by
  have s : stripe (steps (core n) n) (2*n) (3*t) := fun j h => leading n j (by omega)
  have c : band (steps (core n) n) x (2*n) a (3*t+(fence n-3*t)) :=
    fun j h => (e j (by omega)).symm
  have h := wash t s c (i-3*t) (by omega)
  rw [show a+3*t+(i-3*t)=a+i by unfold fence at *;omega,
      show 2*n+3*t+(i-3*t)=2*n+i by omega] at h
  rw [←h, show steps (core n) n=steps (steps (core n) (n-t)) t by
    rw [←steps_add,Nat.sub_add_cancel l],reverse_cancel]
  exact quiet _ _ _ (by omega)

theorem Guarded.reset (e : Guarded x a n) : Reset x (a+fence n) n := by
  intro j l
  have u := e.zeros (j+1) l (5*n) (by omega) (by unfold fence;omega)
  have v := e.zeros (j+1) l (5*n+1) (by omega) (by unfold fence;omega)
  rw [passes] at u v
  rw [fence,←Nat.add_assoc,two_bits,Nat.add_assoc,v,u]
  rfl

theorem Guarded.crop (e : Guarded x a n) (t : Nat) (l : t≤n) (i : Nat) :
    passes x t (a+fence n+i)=passes (fun j => x (a+fence n+j)) t i := by
  have h := isolated e.reset (origin (fun j => x (a+fence n+j)) n)
    (r:=i+1) (by intro k _;rw [Nat.zero_add]) t l i (by omega)
  simpa only [Nat.zero_add] using h

end Rule30.RingChoice
