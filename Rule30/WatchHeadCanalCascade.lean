import Rule30.WatchHeadCanalPacket

/-! Check a whole passage through a fixed 41-cell interval.
The eastern prefix contracts by at most one site per step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Packet Plan.Packed

def nextWord (t z : Nat) := evolve (join 1 1 (clock t).toNat z) 1
def scan : Nat → Nat → Nat → Option Nat
  | _,z,0 => some z
  | t,z,k+1 => if clock t || !(z.testBit 0) then
      scan (t+1) (nextWord t z) k else none

structure Hop where
  ticks : Nat
  word : Nat

def pre (z : Nat) := join 1 41 0xb43a3761b3 z

def checkLine : Nat → List Hop → Bool
  | z,[] => agree 16 z 0xadb
  | z,h::hs =>
    match scan 12 (pre z) h.ticks with
    | none => false
    | some w =>
      decide ((12+h.ticks)%13=11) && w.testBit 0 && agree 16 w h.word && checkLine w hs

def need : List Hop → Nat
  | [] => 16
  | h::hs => h.ticks-41+need hs

def total : List Hop → Nat
  | [] => 0
  | h::hs => h.ticks+total hs

def Route : Row → Int → List Hop → Prop
  | x,b,[] => Pulse x b
  | x,b,h::hs =>
    trace x (b-41) 12 h.ticks ∧ hit (run x h.ticks) (b-41) ∧
    Has (run x h.ticks) (b-41+1) 16 h.word ∧ Route (run x h.ticks) (b-41) hs

variable {x : Row} {b : Int} {t z w k m : Nat}

theorem wide (hs : List Hop) : 16≤need hs := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => rw [need];omega

theorem scanned (h : Lower x b t) (p : Has x (b+1) (k+m) z)
    (e : scan t z k=some w) :
    trace x b t k ∧ Has (run x k) (b+1) m w := by
  induction k generalizing x t z with
  | zero =>
    simp only [scan,Option.some.injEq] at e
    rw [Nat.zero_add] at p
    exact ⟨⟨fun i l => by omega,h⟩,e ▸ p⟩
  | succ k ih =>
    rw [scan] at e
    split at e
    · rename_i pass
      rw [Bool.or_eq_true,Bool.not_eq_true'] at pass
      have dark : ¬hit x b := by
        rintro ⟨g,f⟩
        have u := p 0 (by omega)
        rw [Int.natCast_zero,Int.add_zero,f] at u
        rw [h.current] at g
        rcases pass with v|v
        · simp [v] at g
        simp [v] at u
      have c : Has x b 1 (clock t).toNat := by
        intro i l
        rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,h.current]
        cases clock t <;> decide
      have f := (c.append p).after (m:=k+m) 1 (by omega)
      obtain ⟨⟨a,l⟩,r⟩ := ih (h.next dark) f e
      rw [show k+1=1+k by omega,run_add]
      refine ⟨⟨?_,?_⟩,r⟩
      · intro i li
        cases i with
        | zero => exact ⟨h,dark⟩
        | succ j =>
          rw [show j+1=1+j by omega,run_add,←Nat.add_assoc]
          exact a _ (by omega)
      rw [←Nat.add_assoc,run_add]
      exact l
    contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
