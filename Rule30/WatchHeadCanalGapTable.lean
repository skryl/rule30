import Rule30.WatchHeadCanalGapHold

/-! A finite transient, ending in the existing free-continuation
lock. Every possible twelfth eastern bit is allowed at each step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)
open Packet Plan.Packed

abbrev Frame := Bool × List Nat

def states : List Frame → List Nat
  | [] => safe 0
  | f::_ => f.2

def update (c : Bool) (v : Nat) (b : Bool) :=
  evolve (join 1 1 c.toNat (join 1 11 v b.toNat)) 1 % 2048

def checks : List Frame → Bool
  | [] => true
  | (c,vs)::fs =>
    decide (∀ z∈vs, (c=false → z.testBit 0=false) ∧
      ∀ b : Bool, update c z b∈states fs) && checks fs

def Holds (x : Row) (fs : List Frame) := ∃ z∈states fs, Has x 1 11 z

private theorem bit (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j e
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

theorem frame {fs : List Frame} {c : Bool} {vs : List Nat} {x : Row}
    (w : x 0=c) (h : Holds x ((c,vs)::fs)) (q : checks ((c,vs)::fs)=true) :
    ¬hit x 0 ∧ Holds (Rule30.step x) fs := by
  rw [checks,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨z,l,a⟩ := h
  obtain ⟨f,g⟩ := q.1 z l
  constructor

  · rintro ⟨i,j⟩
    have u := a 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,f (w.symm.trans i),show x 1=true from j] at u
    contradiction
  refine ⟨_,g (x 12),?_⟩
  have u := bit x 0
  rw [w] at u
  have v := (u.append (a.append (bit x 12))).after (m:=11) 1 (by decide)
  intro i r
  rw [update,show 2048=2^11 by decide,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and]
  exact v _ r

theorem tail {fs : List Frame} {x : Row} (w : West x (fs.map Prod.fst))
    (h : Holds x fs) (q : checks fs=true) :
    Compare.Clear x fs.length ∧ Locked (run x fs.length) 0 0 := by
  induction fs generalizing x with
  | nil => exact ⟨fun _ l => by simp at l,w.start,h⟩
  | cons f fs ih =>
    obtain ⟨c,vs⟩ := f
    rw [List.map_cons] at w
    have a := frame w.head h q
    rw [checks,Bool.and_eq_true] at q
    obtain ⟨d,r⟩ := ih (w.step a.1) a.2 q.2
    rw [List.length_cons,show fs.length+1=1+fs.length by omega,run_add]
    refine ⟨?_,r⟩
    intro k l
    cases k with
    | zero => exact fun e => a.1 ((atZero _).mp e)
    | succ k =>
      rw [show k+1=1+k by omega,run_add]
      exact d k (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
