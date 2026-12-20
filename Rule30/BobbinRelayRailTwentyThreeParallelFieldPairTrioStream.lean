import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioPin
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverTriple

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Any stream of bits may occupy consecutive slots. The shorter
and longer programs are separate uniform layouts. The input
bits change exactly one initial site each, and the remaining
stock is the same program tail at every step.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Stream

abbrev Input := Nat → Bool

def rules (c : Bool) (a : Input) (j : Nat) : Tape :=
  fun i => record c (a (j+i/width c)) empty (i%width c)

def board (c : Bool) (a : Input) := Machine.Fixed.supply 0 false (rules c a 0)
def port (c : Bool) (j : Nat) := 16+width c*j
def clock (c : Bool) (j : Nat) := 12*rate c*j

def state (c : Bool) (a : Input) : Nat → Mode
  | 0 => 0
  | j+1 => output c (a j) (state c a j)

def count (c : Bool) (a : Input) : Nat → Nat
  | 0 => 0
  | j+1 => count c a j+gain c (state c a (j+1))

def rest (c : Bool) (s : Tape) :=
  if c then prefixTape (parse "101") (Write.load true (prefixTape (parse "100100000") s))
  else suffix s

theorem shape (c b : Bool) (s : Tape) :
    record c b s=Write.load (!b) (rest c s) := by cases c <;> rfl

theorem early (c b : Bool) (s t : Tape) (j : Nat) (l : j<width c) :
    record c b s j=record c b t j := by
  have y : ∀i<width c-34,rest c s i=rest c t i := by
    rw [show width c-34=Field.width (parse "101")+(width c-34-Field.width (parse "101"))
      by cases c <;> decide]
    unfold rest suffix
    cases c
    · apply Five.Lever.beforeTape
      intro i v
      rw [Write.load,Write.load,Rec.concat,Rec.concat]
      split
      · rfl
      exact Field.early _ _ _ _ (by change i<124 at v;change i-34<90;omega)
    · apply Five.Lever.beforeTape
      intro i v
      rw [Write.load,Write.load,Rec.concat,Rec.concat]
      split
      · rfl
      exact Field.early _ _ _ _ (by change i<172 at v;change i-34<138;omega)
  rw [shape,shape,Write.load,Write.load,Rec.concat,Rec.concat]
  split
  · rfl
  exact y _ (by omega)

variable (c : Bool) (a : Input)

theorem expose (j : Nat) : rules c a j=record c (a j) (rules c a (j+1)) := by
  funext i
  by_cases l : i<width c
  · rw [rules,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact early _ _ _ _ _ l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : width c≤i)
  have u := congrFun (action c (a j) 0 |>.tail (rules c a (j+1))) r
  rw [drop] at u
  rw [u,rules,rules,show j+(width c+r)/width c=j+1+r/width c by cases c <;> unfold width <;> simp <;> omega,
    show (width c+r)%width c=r%width c by cases c <;> unfold width <;> simp <;> omega]

theorem stable (j : Nat) : Stable (rules c a j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose c a j]
    have e (s : Tape) :
        Repeat.unscan history (record c (a j) s)=record c (a j) (Repeat.unscan history s) := by
      rw [shape,shape,Write.passive]
      cases c <;> simp only [rest,if_false,if_true,Bool.false_eq_true,suffix,passiveAll,Write.passive]
    rw [e]
    by_cases l : i<width c
    · exact early _ _ _ _ _ l
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : width c≤i)
    change drop (record c (a j) _) (width c) r=drop (record c (a j) _) (width c) r
    rw [(action c (a j) 0).tail,(action c (a j) 0).tail]
    exact ih r (by cases c <;> unfold width <;> simp <;> omega) _

theorem boot : State (board c a) 16 0 0 ∧ drop (board c a) 16=rules c a 0 := by
  obtain ⟨h,d⟩ := Machine.Fixed.start 0 false (rules c a 0)
  exact ⟨⟨h.pulses,h.mark⟩,d⟩

theorem literal (j : Nat) : drop (board c a) (port c j)=record c (a j) (rules c a (j+1)) := by
  rw [port,Rec.split,(boot c a).2,←expose]
  funext i
  rw [drop,rules,rules,show 0+(width c*j+i)/width c=j+i/width c by cases c <;> unfold width <;> simp <;> omega,
    show (width c*j+i)%width c=i%width c by cases c <;> unfold width <;> simp <;> omega]

theorem flow (j : Nat) :
    State (steps (board c a) (clock c j)) (port c j) (count c a j) (state c a j) ∧
    drop (steps (board c a) (clock c j)) (port c j)=rules c a j := by
  induction j with
  | zero => exact boot _ _
  | succ j ih =>
    obtain ⟨g,t⟩ := step (by unfold port;omega) ih.1 (ih.2.trans (expose c a j))
    rw [stack,cycle (stable c a (j+1))] at t
    rw [show port c (j+1)=port c j+width c by unfold port;rw [Nat.mul_succ,Nat.add_assoc],
      clock,Nat.mul_succ,steps_add,count,state]
    exact ⟨g,t⟩

end Stream

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
