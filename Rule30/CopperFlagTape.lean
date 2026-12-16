import Rule30.CopperDuoResult

/-! Scan for 0110 anywhere, and bound the history of a full pass. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

def mark : Word := [false,true,true,false]
def carries (w : Word) := ∃u v : Word,w=u++mark++v
def front (w : Word) := ∃v : Word,w=mark++v

inductive State where
| init | one | two | three | bad
deriving DecidableEq

open State

def scan : State → Word → State
  | q, [] => q
  | init, false::w => scan one w
  | init, true::w => scan init w
  | one, false::w => scan one w
  | one, true::w => scan two w
  | two, false::w => scan one w
  | two, true::w => scan three w
  | three, false::w => scan bad w
  | three, true::w => scan init w
  | bad, _::_ => bad

theorem scanned (q : State) (u v : Word) :
    scan q (u++v)=scan (scan q u) v := by
  induction u generalizing q with
  | nil => simp [scan]
  | cons b u ih =>
    cases q <;> cases b <;> cases v <;> simp [scan,ih]

theorem clean {w : Word} (h : scan init w≠bad) : ¬carries w := by
  rintro ⟨u,v,rfl⟩
  apply h
  rw [scanned,scanned]
  cases scan init u <;> cases v <;> rfl

variable {p : CTS.Program} (s : CTS.Config p) (k : Nat)

/-- Before an entire tape has been removed, every intermediate tape
is a segment of the initial tape followed by the actual emissions. -/
theorem history (l : k≤s.tape.length) :
    ∃y : Word, (iterateSource CTS.next s k).tape=s.tape.drop k++y ∧
      ∀i≤k,∃z : Word,(s.tape++y).drop i=(iterateSource CTS.next s i).tape++z := by
  induction k generalizing s with
  | zero =>
    refine ⟨[],by simp [iterateSource],?_⟩
    intro i h
    rw [show i=0 by omega];exact ⟨[],rfl⟩
  | succ k ih =>
    cases s with
    | mk f w =>
      cases w with
      | nil => simp at l
      | cons b w =>
        let s : CTS.Config p := ⟨f,b::w⟩
        let r := if b then p.rules f else []
        have e : (CTS.next s).tape=w++r := by cases b <;> simp [s,CTS.next,r]
        change k+1≤(b::w).length at l
        rw [List.length_cons] at l
        obtain ⟨v,g,h⟩ := ih (CTS.next s) (by rw [e,List.length_append];omega)
        refine ⟨r++v,?_,?_⟩
        · change (iterateSource CTS.next (CTS.next s) k).tape=(b::w).drop (k+1)++(r++v)
          rw [g,e,List.drop_append_of_le_length (by omega),List.drop_succ_cons,List.append_assoc]
        intro i a
        cases i with
        | zero => exact ⟨r++v,rfl⟩
        | succ i =>
          obtain ⟨z,f⟩ := h i (by omega)
          rw [e,List.append_assoc] at f
          exact ⟨z,f⟩

end Rule30.Copper.Flag
