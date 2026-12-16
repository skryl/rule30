import Rule30.CopperGuardHarborBayTwin

/-! Actual instructions on the moving program's high branch.
The measured clock gates are checked directly from its seed. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

def afterClear (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => if z%524288=0x7b173 then afterClear (Quick.Decade.next z) k else 0

def lastWord : Nat → Nat
  | 0 => live false + 1024*460
  | 1 => live true + 1024*169
  | 2 => live false + 1024*278
  | 3 => live true + 1024*41
  | _ => live false + 1024*486

theorem prologue (h : afterClear z k≠0) :
    (∀j<k,round z j%524288=0x7b173) ∧ afterClear z k=round z k := by
  induction k generalizing z with
  | zero => exact ⟨fun _ l => by omega,rfl⟩
  | succ k ih =>
    rw [afterClear] at h ⊢
    split at h
    next e =>
      obtain ⟨q,a⟩ := ih h
      rw [if_pos e,tap,a]
      refine ⟨?_,rfl⟩
      intro j l
      cases j with
      | zero => exact e
      | succ j => rw [tap];exact q j (by omega)
    contradiction

set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

private theorem checked : afterClear (Twin.seed true) 1650≠0 ∧
    ∀j : Fin 5,round (afterClear (Twin.seed true) 1650) j.val%524288=lastWord j.val := by
  decide +kernel

theorem raw (k : Nat) :
    word (sample (Twin.start true) k) 1 19=round (Twin.seed true) k%524288 := by
  rw [sample,Twin.start,Quick.Decade.full (valid (Twin.survived true).1),pack]

theorem clears (l : k<1650) :
    word (sample (Twin.start true) k) 1 19=live false+1024*492 := by
  rw [raw]
  exact (prologue checked.1).1 k l

theorem finish (l : k<5) :
    word (sample (Twin.start true) (1650+k)) 1 19=lastWord k := by
  have w (z k j : Nat) : round z (k+j)=round (round z k) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [←Nat.add_assoc,round,ih]; rfl
  rw [raw,w,←(prologue checked.1).2]
  exact checked.2 ⟨k,l⟩

end Bay

end Rule30.Copper.GuardHarbor
