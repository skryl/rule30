import Rule30.WatchHeadCanalBeatDrive

/-! The four-bit handoff and the recurring twelve-tick interval.
The states allow an arbitrary eighth site at every step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Packet Plan.Packed

def masks : Nat → List Nat
  | 0 => [42,106]
  | 1 => [43,107]
  | 2 => [40,104]
  | 3 => [44,108]
  | 4 => [6,22,38,70,86,102,118]
  | 5 => [10,18,50,58,74,82,106,114,122]
  | 6 => [10,26,30,42,62,74,90,94,122,126]
  | 7 => [2,10,26,34,42,66,74,90,98,106,122]
  | 8 => [6,10,26,42,54,70,74,90,102,106,118,122]
  | 9 => [10,18,26,42,58,74,82,90,106,122]
  | 10 => [10,26,42,62,74,90,94,106,122,126]
  | 11 => [2,10,26,42,66,74,90,106,122]
  | 12 => [6,10,26,42,70,74,90,102,106,122]
  | 13 => [11,27,43,59,75,91,107,123]
  | 14 => [8,24,40,72,88,104,120]
  | 15 => [12,28,44,76,92,108,124]
  | _ => []

def phase (t : Nat) := if t<4 then t else 4+(t-4)%12
def ending := [false,true,false,false]
def rail (t : Nat) := if t<4 then prepare (ending.drop t) else floor (t-4)
def cell (t : Nat) := if t<4 then decide (t=1) else clock (t-4)

theorem unroll (t : Nat) : rail t=shove (rail (t+1)) (cell t) := by
  by_cases h : t<4
  · rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  rw [rail,if_neg h,rail,if_neg (by omega),cell,if_neg h,
    show t+1-4=t-4+1 by omega,restores]

def update (b : Bool) (z : Nat) (v : Bool) :=
  evolve (join 1 1 b.toNat (join 1 7 z v.toNat)) 1 % 128

theorem checked (t z : Nat) (l : z∈masks (phase t)) :
    (cell t=false → z.testBit 0=false) ∧
    ∀ v : Bool,update (cell t) z v∈masks (phase (t+1)) := by
  have tab : ∀ p : Fin 16, ∀ w∈masks p.val,
      (cell p.val=false → w.testBit 0=false) ∧
      ∀ v : Bool,update (cell p.val) w v∈masks (phase (p.val+1)) := by decide +kernel
  have b : phase t<16 := by unfold phase;split <;> omega
  have f := tab ⟨_,b⟩ _ l
  have c : cell (phase t)=cell t := by
    by_cases u : t<4
    · rw [phase,if_pos u]
    rw [phase,if_neg u,cell,if_neg (by omega),cell,if_neg u,clock,clock,Nat.add_sub_cancel_left,Nat.mod_mod]
  have n : phase (phase t+1)=phase (t+1) := by
    unfold phase;repeat' first | split | omega
  simpa only [c,n] using f

def Active (x : Row) (t : Nat) :=
  West x (rail t) ∧ ∃ z∈masks (phase t), Has x 1 7 z

private theorem bit (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j e
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

variable {x : Row} {t : Nat}

theorem Active.high (p : Active x t) : x 0=cell t := by
  have h := p.1
  rw [unroll t] at h
  exact h.head

theorem Active.next (p : Active x t) : ¬hit x 0 ∧ Active (Rule30.step x) (t+1) := by
  have v := p.high
  obtain ⟨w,z,l,h⟩ := p
  rw [unroll t] at w
  obtain ⟨a,b⟩ := checked _ _ l
  have s : ¬hit x 0 := by
    rintro ⟨m,n⟩
    have g := h 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,a (v.symm.trans m),show x 1=true from n] at g
    contradiction

  refine ⟨s,w.shift s,_,b (x 8),?_⟩
  have u := bit x 0
  rw [v] at u
  have e := (u.append (h.append (bit x 8))).after (m:=7) 1 (by decide)
  intro i r
  rw [update,show 128=2^7 by decide,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and]
  exact e _ r

theorem Active.after (p : Active x 0) (j : Nat) : Active (run x j) j := by
  induction j with
  | zero => exact p
  | succ j ih => exact ih.next.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
