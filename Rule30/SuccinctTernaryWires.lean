import Rule30.SuccinctTernarySeed

/-!
Exactly eleven variable pins in a record. The locations count from
its eastern end, in order of increasing ray index. Each is a positive
copy of a single digit. All other sites are constants.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

open Complexity.Positive (Pin)

def names : Script Index → Nat → List (Nat × Index)
  | [], _ => []
  | (c,p)::w, n =>
    let rest := names w (n+c.size)
    match p with
    | .x k => (n+c.pin,k)::rest
    | _ => rest

theorem lower (w : Script Index) (n i : Nat) (k : Index) (h : (i,k)∈names w n) : n≤i := by
  induction w generalizing n with
  | nil => simp [names] at h
  | cons a w ih =>
    obtain ⟨c,p⟩ := a
    cases p <;> simp only [names,List.mem_cons,Prod.mk.injEq] at h
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ h)
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ h)
    rcases h with h|h
    · omega
    exact Nat.le_trans (Nat.le_add_right _ _) (ih _ h)

theorem locate (w : Script Index) (n i : Nat) (k : Index) :
    SelectMap.position w i=.x k ↔ (n+i,k)∈names w n := by
  induction w generalizing n i with
  | nil => simp [SelectMap.position,names]
  | cons a w ih =>
    obtain ⟨c,p⟩ := a
    have port : c.pin<c.size := by cases c <;> decide
    rw [SelectMap.position]
    by_cases b : i<c.size
    · have no : (n+i,k)∉names w (n+c.size) := by
        intro h
        have l := lower _ _ _ _ h
        omega
      rw [if_pos b]
      split
      next e =>
        subst i; cases p <;> simp [names,no,eq_comm]
      next e =>
        have neq : n+i≠n+c.pin := by omega
        have con (v : Bool) : Complexity.Uniform.literal v≠(Pin.x k) := by
          cases v <;> simp [Complexity.Uniform.literal]
        cases p <;> simp [names,neq,no,con]
    rw [if_neg b,ih (n+c.size),show n+c.size+(i-c.size)=n+i by omega]
    have neq : n+i≠n+c.pin := by omega
    cases p <;> simp [names,neq,Nat.ne_of_gt (show c.pin<i by omega)]

def sites : List (Nat × Index) :=
  [(11835,0),(19185,0),(28605,1),(38191,1),(47777,1),(66949,2),
   (76535,2),(86121,2),(126793,0),(136379,0),(145965,1)]

theorem table : names record 0=sites := by decide +kernel

theorem exactPins (i : Nat) (k : Index) :
    SelectMap.position record i=.x k ↔ (i,k)∈sites := by
  simpa only [table,Nat.zero_add] using locate record 0 i k

theorem recordBit (s : Stream) (j i : Nat) (h : i<173282) :
    start s (-36-↑(173282*j+i:Nat))=
      Complexity.Positive.load (s j) (SelectMap.position record i) := by
  rw [direct,show (173282*j+i)/173282=j by omega,show (173282*j+i)%173282=i by omega]

theorem literal (s : Stream) (j i : Nat) (k : Index) (h : i<173282) (e : (i,k)∈sites) :
    start s (-36-↑(173282*j+i:Nat))=s j k := by
  rw [recordBit _ _ _ h,(exactPins i k).mpr e]
  rfl

theorem fixed (s v : Stream) (j i : Nat) (h : i<173282) (e : ∀k,(i,k)∉sites) :
    start s (-36-↑(173282*j+i:Nat))=start v (-36-↑(173282*j+i:Nat)) := by
  rw [recordBit _ _ _ h,recordBit _ _ _ h]
  cases a : SelectMap.position record i with
  | z | o => rfl
  | x k => exact False.elim (e k ((exactPins _ _).mp a))

end Rule30.Succinct.Ternary
