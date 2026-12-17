import Rule30.BobbinLogicQuotientRead

/-! All six inputs are literal runs. The same fixed spacers work for
all data. The intermediate state contains fresh, replaceable operands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
open Drift (Sends flat)
set_option Elab.async false

def guard (k : Nat) := Drift.control false (stem k)
def spacer (k : Nat) := Drift.deposit (stem k).length [3]
def store (k : Nat) (f : Words) :=
  guard k ++ banks (spacer k) (layout (origin k) f)

def array (k m : Nat) (f : Words) : State :=
  ⟨4,left k [4] ++ Scale.unary m ++ store k f⟩

def latch (k : Nat) := below (left k [4]) (flat (stem k).length)
def poised (k n : Nat) (f : Words) : State :=
  ⟨4,latch k ++ rep (armed k) n ++ banks [3] (layout (origin k) f)⟩

theorem keep (n m : Nat) : Drift.Wait n (Reel.ticks 1 m) (Reel.ticks 1 m) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : ([4] : Tape) ++ flat n = flat (n+1) := by
      rw [flat,flat,List.replicate_succ];rfl
    rw [Drift.Wait,←e]
    exact (Sends.row (ones 4 m)).thenRun ih

theorem retain (k : Nat) (f : Words) :
    Sends (stem k) (store k f) (flat (stem k).length) (banks [3] (layout (origin k) f)) := by
  have part (m : Nat) : Drift.Wait (stem k).length (sectionAt (spacer k) m) (sectionAt [3] m) :=
    (keep (stem k).length m).join (Drift.deposit_ok (stem k).length [3])
  have a : Sends (stem k) (guard k) (flat (stem k).length) [] := Drift.erased false _
  let g := layout (origin k) f
  have b := ((((part (g 0)).join (part (g 1))).join (part (g 2))).join (part (g 3))).join (part (g 4))
  have c := a.join b
  rw [List.nil_append] at c
  exact c

theorem latchActs (k : Nat) :
    act (left k [4]) (flat (stem k).length)=stem k ∧
      send 4 (latch k)=⟨origin k,[4]⟩ := by
  have e : flat (dates k).length=flat (stem k).length ++ [4] := by
    rw [dates,List.length_append,List.length_singleton,Drift.flat.add];rfl
  have h := left_ok k [4]
  rw [e,dates] at h
  have a := Reel.leading h.1 (by rw [flat,List.length_replicate])
  rw [Sends,Action.extend,Action.below.append,a] at h
  have b := List.append_cancel_left h.1
  rw [act,act,List.cons.injEq] at b
  rw [below,below] at h
  unfold latch
  have c := congr (congrArg State.mk b.1) h.2
  exact ⟨a,c⟩

/-- The last three sweeps depend solely on this generated state.
The address is present as ready cells before any bank has been read. -/
theorem generate (k n : Nat) (f : Words) :
    turns (array k (5^k*n) f) (9*k+9)=poised k n f := by
  have c := (latchActs k).1
  have d := (before k n).join (retain k f)
  rw [←length_stem,array,List.append_assoc]
  apply Eq.trans (Spool.held (m := (stem k).length) (by
    rw [←Drift.flat,Action.append,c,d.1]))
  rw [←Drift.flat,Action.below.product,c,d.2,poised,latch,List.append_assoc]

theorem routeData (k n : Nat) (f : Words) :
    turn (poised k n f)=result k n [4] (banks [3] (layout (origin k) f)) := by
  rw [poised,turn,List.append_assoc,send.append,(latchActs k).2]
  change pre [4] (send (origin k) _) = _
  rw [send.append,use,result,pre.assoc]

theorem actOn (k n : Nat) (f : Words) :
    (turns (poised k n f) 3).ones.head?=some (phase (f (phase n))) := by
  change (turn (turn (turn (poised k n f)))).ones.head?=_
  rw [routeData]
  exact read _ _ _

theorem access (k n : Nat) (f : Words) :
    (turns (array k (5^k*n) f) (9*k+12)).ones.head?=some (phase (f (phase n))) := by
  rw [show 9*k+12=9*k+9+3 by omega,turns.add,generate,actOn]

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
