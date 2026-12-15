import Rule30.QuickStopFreeLookResult
import Rule30.QuickStopBinaryInput

/-! The program is ε, 11, 100. Its reserved phase-one output is
read on two data taps of the same moving clock used for commands.
Changing the original tape from 00 to 01 changes only site 71. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Fast (Clock Top)

def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := if i.val=0 then [] else if i.val=1 then [true,true] else [true,false,false]

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 3
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [] else if i.val=1 then [true,true] else [true,false,false]).length≤3
    split
    · decide
    split <;> decide

def tape (b : Bool) : Word := [false,b]
def word (b : Bool) := 0x72809869a9 ||| (b.toNat <<< 32)
def strip := 0x3cc2a5a8e
def load (b : Bool) := strip ||| (word b <<< 38)
def start (b : Bool) := seedRow (load b)
def current (b : Bool) := Flare.Focus.Path.state program (tape b)

variable (b : Bool)

theorem ready : Primed (start b) := by
  apply init
  cases b <;> decide

theorem upper : Top (start b) 39 (word b) := by
  intro i
  rw [show (39:Int)+↑i=1+↑(38+i:Nat) by omega,start,seedRow,Decade.east,load,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : strip<2^38)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem right : Flare.Prefix.End (start b) 77 := by
  constructor
  · have v : start b 77=(word b).testBit 38 := upper b 38
    rw [v]
    cases b <;> decide
  intro i hi
  rw [show i=39+↑(i-39).toNat by omega,upper b (i-39).toNat]
  have h : word b<2^39 := by cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem switch : Flare.Copy.flip (start b) 71=start (!b) := by
  funext i
  by_cases w : i≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,i= -↑u := ⟨(-i).toNat,by omega⟩
    rw [Flare.Copy.flip,if_neg (by omega),(ready _).1,(ready _).1]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  have g : load (!b)=load b ^^^ 2^70 := by cases b <;> decide
  rw [Flare.Copy.flip,start,start,seedRow,seedRow,Decade.east,Decade.east,g,
    Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : j=70
  · subst j
    rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem returns : walk (word b) 2>>>36=word b>>>36 := by cases b <;> decide

def clock := Port.Queue.mount (ready b) (upper b) (by decide) 36 1 (Binary.age 0 (tape b)) (returns b)

theorem loaded : Binary.Loaded (clock b) program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (word b).testBit (36+i.val))=Fast.raw program := by cases b <;> decide
  apply Eq.trans _ h
  unfold Binary.table
  congr 1
  funext i
  rw [←upper b]
  exact congrArg (start b) (show (75:Int)+↑i.val=39+↑(36+i.val:Nat) by omega)

theorem read :
    (clock b).x=start b ∧ (clock b).d=75 ∧ (clock b).P=2 ∧
    (clock b).E=Binary.age 0 (tape b) ∧
    ∀ n,Binary.table (clock b) 5 ((clock b).row n)=[true,true,true,false,false] :=
  ⟨rfl,rfl,rfl,rfl,Binary.read _ (loaded b)⟩

theorem taps : (clock b).tap 1=73 ∧ (clock b).tap 2=71 ∧ (clock b).tap 3=70 := by
  refine ⟨(clock b).locate ((upper b).higher 34) 1 ?_,
          (clock b).locate ((upper b).higher 32) 2 ?_,
          (clock b).locate ((upper b).higher 31) 3 ?_⟩
  all_goals rw [(read b).2.2.1];cases b <;> decide +kernel

theorem last : (clock true).tap 4=66 :=
  (clock true).locate ((upper true).higher 27) 4 (by rw [(read _).2.2.1];decide +kernel)

end Rule30.Quick.Stop.Free.Port.Chime
