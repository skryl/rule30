import Rule30.ClockLimitTrigger

/-!
At a cut between letters the number of matches so far is present
as a literal arrival date. Every unused letter and the eventual
output train are still in the same phase.
-/
namespace Rule30.ClockLimit
open ForwardLoom
open Weave (Block width offset state duration wait Cold Hot Loaded)
open ForwardLoom.Weave.Block
open Ruler (frame)

def units (u : List Bool) := u.flatMap piece
def short (b : Bool) :=
  (List.replicate 36 (Weave.triple b)).flatten ++ List.replicate 5 turn

def arrival (m i : Nat) := 725+112608*m+1224*i

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem short_step (b : Bool) : piece b=short b++[turn] ∧
    width (short b)=146070 ∧ offset (short b)=3436 ∧
    Weave.time (short b) true = 111628+1224*b.toNat ∧ state (short b) true=false := by
  cases b <;> decide +kernel

theorem unit_step (b : Bool) :
    Weave.time (piece b) true=112608+1224*b.toNat ∧ state (piece b) true=true := by
  cases b <;> decide +kernel

theorem chart (u : List Bool) :
    width (units u)=147312*u.length ∧ offset (units u)=3468*u.length ∧
    Weave.time (units u) true=112608*u.length+1224*u.count true ∧
    state (units u) true=true := by
  induction u with
  | nil => decide
  | cons b u ih =>
    change width (piece b++units u)=_ ∧ offset (piece b++units u)=_ ∧
      Weave.time (piece b++units u) true=_ ∧ state (piece b++units u) true=_
    rw [Weave.width_add,Weave.offset_add,Weave.time_add,Weave.state_add,
      (unit_step b).2,(unit_step b).1,(size b).1,(size b).2,List.length_cons]
    refine ⟨by omega,by omega,?_,ih.2.2.2⟩
    cases b <;> simp [List.count_cons,ih.2.2.1] <;> omega

theorem join_text (u v : List Bool) :
    program (text (u++v))=units u++program (text v) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append,concat,ih,← List.append_assoc]
    rfl

def raw (w : List Bool) (k : Nat) :=
  insert (top (text w) k true) (program (text w)) (length (text w) k) (finish (text w) k)

theorem raw_loaded (w : List Bool) (k : Nat) :
    Loaded (raw w k) (inlet w.length k) (program (text w)++train (copies w.length k)) ∧
      raw w k (inlet w.length k+957)=true := by
  have e := shapes w k
  obtain ⟨a,b⟩ := valid (text w) k true
  rw [e.2.2.2.1,blocks,e.2.1] at a
  rw [e.2.2.2.1] at b
  have stable (r : Int) (h : 0≤r) : raw w k r=top (text w) k true r :=
    above _ _ _ _ _ h
  refine ⟨⟨?_,fun i hi => (stable _ (by unfold inlet;omega)).trans (a.2 i hi)⟩,
    (stable _ (by unfold inlet;omega)).trans b⟩

  have c (zs : List Block) (p : Nat) (j : Int)
      (lo : ↑(width zs)≤j) (z : Cold (top (text w) k true) j p zs) :
      Cold (raw w k) j p zs := by
    induction zs generalizing p j with
    | nil => trivial
    | cons y zs ih =>
      rw [width] at lo
      constructor
      · intro i hi
        rw [stable _ (by omega)]
        exact z.1 i hi
      exact ih _ _ (by omega) z.2
  apply c _ _ _ _ a.1
  rw [Weave.width_add,(properties w).1,(counts _).1,inlet]
  omega

end Rule30.ClockLimit
