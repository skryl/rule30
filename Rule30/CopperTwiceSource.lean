import Rule30.CopperTwiceAlarm

/-! The input words 101 and 1010 perform two real writes of the
same even-length block. In the short word the next head was just
generated. The extra zero in the long word changes the phase at
which the blocks are consumed. -/
namespace Rule30.Copper.Twice
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)

def zeros (k : Nat) : Word := List.replicate (2*k) false
def block (m : Nat) := true::false::zeros m
def length (m : Nat) := 2+2*m
def program (m : Nat) : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then block m else []⟩

theorem count (m : Nat) : (block m).length=length m := by
  simp [block,zeros,length];omega

def target (m : Nat) : Plan.Target :=
  ⟨program m,⟨1,by change 1<2;decide⟩,length m,by unfold length;omega,by
    intro i
    change (if i.val=0 then block m else []).length≤length m
    split
    · exact Nat.le_of_eq (count m)
    exact Nat.zero_le _⟩

def tail (b : Bool) : Word := if b then [] else [false]
def input (b : Bool) := true::false::true::tail b
def first (m : Nat) := CTS.initial (program m)
def second (m : Nat) (w : Word) : CTS.Config (program m) := ⟨(target m).mark,w⟩
def generated (m : Nat) := block m++block m
def current (m : Nat) (b : Bool) := state (program m) (input b)
def clear {m : Nat} (s : CTS.Config (program m)) := ¬CTS.halted s ∧ ¬(target m).marked s

variable (m : Nat) (b : Bool)

theorem frontClear (a : Bool) (w : Word) : clear (first m (a::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun e =>
    (by decide : (0:Nat)≠1) (congrArg Fin.val e.1)⟩

theorem zeroClear (w : Word) : clear (second m (false::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun e => Bool.false_ne_true (Option.some.inj e.2)⟩

theorem oneWrite :
    current m b 1=second m (false::true::(tail b++block m)) := rfl

theorem nextHead : current m b 2=first m (true::(tail b++block m)) := by
  rw [current,successor,←current,oneWrite]
  simp [second,first,CTS.initial,CTS.next,target,program]

theorem twoWrites : current m b 3=second m (tail b++generated m) := by
  rw [current,successor,←current,nextHead]
  simp [second,first,CTS.initial,CTS.next,target,program,generated,List.append_assoc]

theorem before (i : Nat) (l : i<3) : clear (current m b i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact frontClear ..
  · rw [oneWrite];exact zeroClear ..
  rw [nextHead];exact frontClear ..

theorem valid : live (program m) (input b) 4 := by
  intro i l
  rcases Nat.eq_or_lt_of_le (show i≤3 by omega) with rfl|e
  · change ¬CTS.halted (current m b 3)
    rw [twoWrites]
    cases b <;> exact fun g => List.cons_ne_nil _ _ g
  exact (before m b _ e).1

theorem generatedMark : (target m).marked (current m true 3) := by
  rw [twoWrites];exact ⟨rfl,rfl⟩

theorem longTape : current m false 4=first m (generated m) := by
  rw [current,successor,←current,twoWrites]
  simp [second,first,CTS.initial,CTS.next,target,program,tail]

end Rule30.Copper.Twice
