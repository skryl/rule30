import Rule30.QuickStopChimeCut

/-! One unedited warm-up of four ticks on every input.
The raw reader starts on that same orbit. Its first two
positive delivery dates are now oscillator returns 2 and 14. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Fast (Clock Top)

def later (c : Clock) (m : Nat) : Clock where
  x := c.row m
  d := c.d
  P := c.P
  E := c.E
  B := c.distance
  H i h := by
    have g := c.add m 1
    rw [Nat.mul_one] at g
    rw [←g,c.fixed _ _ h,c.fixed _ _ h]
  L j := by
    rw [←c.add]
    exact (c.front m j).1

theorem laterRow (c : Clock) (m n : Nat) : (later c m).row n=c.row (m+n) :=
  (c.add m n).symm

theorem laterTap (c : Clock) (m j : Nat) : (later c m).tap j=c.tap j := by
  have e := (later c m).change j
  rw [laterRow] at e
  have g := c.front m j
  rcases Int.lt_trichotomy ((later c m).tap j) (c.tap j) with p|p|p
  · exact False.elim (g.1 (e.2 _ p))
  · exact p
  exact False.elim (e.1 (g.2 _ p))

inductive Mode where | active | zero | loop
deriving DecidableEq
open Mode

def input (s : Mode) := decide (s≠zero)
def lastBit (s : Mode) := decide (s=loop)
def program (s : Mode) : CTS.Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [true] else [true,false,lastBit s]
def tape (s : Mode) : Word := [input s]
def current (s : Mode) := Flare.Focus.Path.state (program s) (tape s)
def tick (s : Mode) (i : Nat) := 4+2*Binary.elapsed (program s) (tape s) i
def word (s : Mode) :=
  0x3083260fd9 ||| ((!input s).toNat <<< 32) ||| ((lastBit s).toNat <<< 39)
def strip := 0xe1924a5a8e
def load (s : Mode) := strip ||| (word s <<< 40)
def start (s : Mode) := seedRow (load s)

variable (s : Mode)

theorem ready : Primed (start s) := by apply init;cases s <;> decide

theorem upper : Top (start s) 41 (word s) := by
  intro i
  rw [show (41:Int)+↑i=1+↑(40+i:Nat) by omega,start,seedRow,Decade.east,load,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : strip<2^40)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem returns : walk (word s) 2>>>36=word s>>>36 := by cases s <;> decide

def base := Port.Queue.mount (ready s) (upper s) (by decide) 36 1
    (Binary.age 0 (tape s)) (returns s)
def clock := later (base s) 2

theorem actual (n : Nat) : (clock s).row n=frame (start s) (4+2*n) := by
  rw [clock,laterRow,Clock.row,show (base s).P=2 from rfl,show 2*(2+n)=4+2*n by omega]
  rfl

theorem programAt : Binary.Loaded (base s) (program s) := by
  have h : (List.ofFn fun i : Fin (Fast.raw (program s)).length =>
      (word s).testBit (36+i.val))=Fast.raw (program s) := by cases s <;> decide
  apply Eq.trans _ h
  unfold Binary.table
  congr 1
  funext i
  rw [←upper s]
  exact congrArg (start s) (show (77:Int)+↑i.val=41+↑(36+i.val:Nat) by omega)

theorem loaded : Binary.Loaded (clock s) (program s) :=
  Binary.read _ (programAt s) 2

theorem header (n : Nat) :
    Binary.table (clock s) 4 (frame (start s) (4+2*n))=[true,true,false,lastBit s] := by
  rw [←actual]
  exact Binary.read _ (loaded s) n

private theorem toggle (r : Mode) (i : Nat) (e : load r=load active ^^^ 2^i) :
    Flare.Copy.flip (start active) (1+↑i)=start r := by
  funext j
  by_cases w : j≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,j= -↑u := ⟨(-j).toNat,by omega⟩
    rw [Flare.Copy.flip,if_neg (by omega),(ready _).1,(ready _).1]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,j=1+↑u := ⟨(j-1).toNat,by omega⟩
  rw [Flare.Copy.flip,start,start,seedRow,seedRow,Decade.east,Decade.east,e,
    Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=u
  · subst i
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false h,Bool.xor_false]

theorem controls :
    Flare.Copy.flip (start active) 73=start zero ∧
    Flare.Copy.flip (start active) 80=start loop :=
  ⟨toggle zero 72 (by decide),toggle loop 79 (by decide)⟩

theorem decoded : start s 73=(!input s) ∧ start s 80=lastBit s := by
  cases s <;> decide

theorem taps :
    (clock active).tap 1=73 ∧ (clock active).tap 2=71 ∧
    (clock active).tap 3=70 ∧ (clock active).tap 4=66 ∧ (clock active).tap 5=65 := by
  let c := base active
  simp only [clock,laterTap]
  refine ⟨c.locate ((upper active).higher 32) 1 ?_,c.locate ((upper active).higher 30) 2 ?_,
          c.locate ((upper active).higher 29) 3 ?_,c.locate ((upper active).higher 25) 4 ?_,
          c.locate ((upper active).higher 24) 5 ?_⟩
  all_goals rw [show c.P=2 from rfl];decide +kernel

end Rule30.Quick.Stop.Free.Port.Beat
