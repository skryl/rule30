import Rule30.BobbinLogicTailResonanceHold

/-! A phase increment of two clears the newly written register and
feeds its value into the next high command. After one more sweep the
front bit of the actual source tape tests one residue out of five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 500000

def readout (x : Nat) (c : Tape) (n : Nat) :=
  (tail c n).write + phase (x+(n+1)/3)

theorem feedback (x : Nat) {c : Tape} {n : Nat} (h : quiet c n) (g : delta c n=2) :
    read (raw x c) (stamp (raw x c) (n+3))=send (readout x c n) (tail c n).ones := by
  rw [Fifo.exact,turns,←Fifo.exact,rewrite x h,g]
  change send (tail c n).write (Drift.shifts (x+(n+1)/3)++(tail c n).ones)=_
  rw [send.append,Drift.moved]
  rfl

def angle (d : Digit) : Digit := if d=2 then 1 else if d=0 then 2 else 3
def target (x : Nat) (c : Tape) (n : Nat) := readout x c n + angle (marker (n+1))

theorem markerType (n : Nat) : marker n=0 ∨ marker n=2 ∨ marker n=4 := by
  unfold marker
  by_cases h : n%3=0
  · simp [h]
  by_cases e : n%3=1 <;> simp [h,e]

theorem leading (p : Digit) (v : Tape) (m : Digit) (a : m=0 ∨ m=2 ∨ m=4) :
    ∃u,(send p (send 1 (m::v)).ones).ones=(p+angle m)::u := by
  rcases a with rfl|rfl|rfl
  · rw [send.cons]
    change ∃u,(send p (1::(send 1 v).ones)).ones=(p+2)::u
    rw [send.cons]
    exact ⟨_,rfl⟩
  · rw [send.cons]
    change ∃u,(send p (2::(send 1 v).ones)).ones=(p+1)::u
    rw [send.cons]
    exact ⟨_,rfl⟩
  · rw [send.cons]
    change ∃u,(send p (3::4::(send 1 v).ones)).ones=(p+3)::u
    rw [send.cons]
    change ∃u,(send (p+1) (4::(send 1 v).ones)).ones=(p+3)::u
    rw [send.cons,←show p+1+2=p+3 by decide +revert]
    exact ⟨_,rfl⟩

theorem head (x : Nat) {c : Tape} {n : Nat} (h : quiet c n) (g : delta c n=2) :
    ∃u,(read (raw x c) (stamp (raw x c) (n+3))).ones=target x c n::u := by
  rw [feedback x h g]
  have a : (tail c n).ones=(send 1 (marker (n+1)::rest c (n+1))).ones := by
    rw [tail,g];rfl
  rw [a]
  exact leading _ _ _ (markerType _)

theorem tip (x : Nat) {c : Tape} {n : Nat} (h : quiet c n) (g : delta c n=2) :
    (line source (raw x c) (stamp (raw x c) (n+4))).head?=
      some (decide (target x c n=0)) := by
  have f (p : Digit) (v : Tape) :
      (children (p::v)).head?=some (decide (p=0)) := by
    rw [children,List.flatMap_cons]
    have e : ∀p : Digit,(birth p).head?=some (decide (p=0)) := by decide
    have a := e p
    cases z : birth p with
    | nil => rw [z] at a;contradiction
    | cons b w => rw [z] at a;exact a
  obtain ⟨u,a⟩ := head x h g
  rw [stamp,produced,a]
  exact f _ _

local instance : Std.Associative (α:=Digit) (·+·) := ⟨by decide⟩
local instance : Std.Commutative (α:=Digit) (·+·) := ⟨by decide⟩

theorem positioned (x : Nat) (c : Tape) (n : Nat) :
    target x c n=target 0 c n+phase x := by
  rw [target,target,readout,readout,Nat.zero_add,Drift.phase_sum]
  ac_rfl

theorem distinguish (x y : Nat) {c : Tape} {n : Nat} (h : quiet c n) (g : delta c n=2) :
    (read (raw x c) (stamp (raw x c) (n+3))).ones.head?=
    (read (raw y c) (stamp (raw y c) (n+3))).ones.head? ↔ x%5=y%5 := by
  obtain ⟨u,a⟩ := head x h g
  obtain ⟨v,b⟩ := head y h g
  rw [a,b,List.head?_cons,List.head?_cons,Option.some.injEq,positioned x,positioned y,
    show ∀i j k : Digit,i+j=i+k ↔ j=k by decide]
  exact Fin.ext_iff

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance
