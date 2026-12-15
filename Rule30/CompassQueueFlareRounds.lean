import Rule30.CompassQueueFastRun
import Rule30.CompassQueueFlareEncoding

/-! Verify a finite sequence of complete waits on a Flare contact by
following the full, growing upper word. No upper cut is imposed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
open Fast (Top)
open Center (word_bit)
open Center.Reverse (word short)

def edge (t : Nat) := bit (46+39*↑t)
def walk (y : Nat) : Nat → Nat
  | 0 => y
  | t+1 => Watched.tick (edge t) (walk y t)

def cycle (y : Nat) := walk y 11

variable {x : Row} {a : Int} {y m n t : Nat}

theorem packed (h : Top x a y) (k : Nat) : word x a k=y%2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases u : i<k
  · rw [word_bit _ _ u,h i,decide_eq_true u,Bool.true_and]
  rw [decide_eq_false u,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem step (b : Base x a (47+39*↑t)) (h : Top x a y) :
    Top (Rule30.step x) a (Watched.tick (edge t) y) := by
  intro i
  cases i with
  | zero =>
    rw [Rule30.step,Watched.tick_zero,Int.natCast_zero,Int.add_zero,
      b _ (by omega),show 47+39*↑t+(a-1-a)=46+39*↑t by omega,
      show x a=y.testBit 0 from (by simpa using h 0),show x (a+1)=y.testBit 1 by simpa using h 1]
    rfl
  | succ i =>
    rw [Rule30.step,Watched.tick_next,show a+↑(i+1:Nat)-1=a+↑i by omega,
      show a+↑(i+1:Nat)+1=a+↑(i+2:Nat) by omega,h i,h (i+1),h (i+2)]

theorem path (b : Armed x a) (h : Top x a y) (u : t≤11) :
    Top (run x t) a (walk y t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact step (b.prefix t (by omega)).1 (ih (by omega))

theorem reading (b : Armed x a) (h : Top x a y) :
    word (run x 11) a 4=cycle y%16 := packed (path b h (by decide)) _

def waits (f : Nat → Bool) : Nat → Nat → Bool
  | 0,y => f y
  | k+1,y => (cycle y%16==8) && waits f k (cycle y)

def due (y : Nat) := !(cycle y%16==8)

theorem through {f : Nat → Bool} (b : Armed x a) (h : Top x a y)
    (e : waits f m y=true) :
    ∃ z, f z=true ∧ Armed (run x (11*m)) a ∧ Top (run x (11*m)) a z ∧
      ∀ j≤m, ¬release x a j := by
  induction m generalizing x y with
  | zero => exact ⟨y,e,b,h,fun j hj => by rw [show j=0 by omega];exact fun v => v b.2⟩
  | succ m ih =>
    rw [waits,Bool.and_eq_true,beq_iff_eq] at e
    have q := b.rearmed ((reading b h).trans e.1)
    obtain ⟨z,g,u,v,s⟩ := ih q (path b h (by decide)) e.2
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    refine ⟨z,g,u,v,?_⟩
    intro j hj
    cases j with
    | zero => exact fun v => v b.2
    | succ j =>
      rw [release,Nat.mul_succ,Nat.add_comm,run_add]
      exact s j (by omega)

theorem releaseAt (b : Armed x a) (h : Top x a y) (e : waits due m y=true) :
    firstLow x a m := by
  obtain ⟨_,g,q,r,s⟩ := through b h e
  rw [due,Bool.not_eq_true',beq_eq_false_iff_ne] at g
  apply b.pulse.mp
  refine ⟨?_,fun j hj => s j (by omega)⟩
  rw [release,Nat.mul_succ,run_add,reading q r]
  exact g

theorem alarm (b : Armed x (site n)) (h : Top x (site n) y) (e : waits due m y=true) :
    first x (11*m+11+flightTime n) :=
  (b.time _).mpr ⟨m,releaseAt b h e,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
