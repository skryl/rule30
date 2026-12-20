import Rule30.TrackSpoolLog

/-! The source family for a configurable number of full eight-rule
passes. Repeat each 0b pair 2^d times. Active blocks double, inactive
blocks halve, and their boundaries remain aligned until the first
inactive singleton. No hypothesis on the sequence of useful bits. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def live (d k : Nat) := 2^(d+k)
def cold (d k : Nat) := 2^(d+1-k)
def piece (d k : Nat) (b : Bool) :=
  if b then letters (live d k) else Choice.zeros (cold d k)
def word (d k : Nat) (bs : Word) := bs.flatMap (piece d k)
def source (d : Nat) (bs : Word) := Weave.start table (true,word d 0 bs)

theorem repeatZero (n : Nat) :
    machine.walk true true (Choice.zeros (n*2))=(true,Choice.zeros n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,show Choice.zeros (n*2+2)=[false,false]++Choice.zeros (n*2) from rfl,
      Weave.Machine.append,show machine.walk true true [false,false]=(true,[false]) from rfl]
    dsimp only
    rw [ih];rfl

theorem twice (d k : Nat) : live d (k+1)=live d k*2 := by
  rw [live,live,←Nat.add_assoc,Nat.pow_succ]

theorem halves (d k : Nat) (l : k≤d) : cold d k=cold d (k+1)*2 := by
  rw [cold,cold,show d+1-k=d+1-(k+1)+1 by omega,Nat.pow_succ]

theorem sizes (d k : Nat) : 0<live d k ∧ 0<cold d k ∧ cold d k≤live d k*2 := by
  unfold live cold
  rw [←Nat.pow_succ]
  exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem inputWord (d : Nat) (b : Bool) : piece d 0 b=many [false,b] (2^d) := by
  cases b
  · have h (n : Nat) : Choice.zeros (n*2)=many [false,false] n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.succ_mul,show Choice.zeros (n*2+2)=false::false::Choice.zeros (n*2) from rfl,ih]
        rfl
    rw [piece,if_neg Bool.false_ne_true,cold,Nat.sub_zero,Nat.pow_succ,h]
  rfl

theorem walk (d k : Nat) (l : k≤d) (bs : Word) :
    machine.walk true true (word d k bs)=(true,word d (k+1) bs) := by
  have h (b : Bool) :
      machine.walk true true (piece d k b)=(true,piece d (k+1) b) := by
    cases b
    · simp only [piece,Bool.false_eq_true,↓reduceIte,halves d k l]
      exact repeatZero _
    simp only [piece,↓reduceIte,twice d k]
    exact active _
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [word,List.flatMap_cons,Weave.Machine.append,h]
    dsimp only
    rw [←word,ih]
    rfl

theorem turn (d k : Nat) (l : k≤d+1) (bs : Word) :
    Code.epoch (source d bs) (2*k)=Weave.start table (true,word d k bs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Code.epoch,Code.epoch,ih (by omega),Weave.first,Weave.second]
    change Weave.start table (Weave.turn machine.compile (true,word d k bs))=_
    rw [Weave.Machine.exactly]
    exact congrArg (Weave.start table) (walk d k (by omega) bs)

theorem tape (d k : Nat) (l : k≤d+1) (bs : Word) (y : Bool) :
    Code.epoch (source d bs) (2*k+y.toNat)=
      (⟨Weave.slot true,Lanes.text true y (word d k bs)⟩ : Window.Config) := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,turn _ _ l];rfl
  rw [Bool.toNat_true,Code.epoch,turn _ _ l,Weave.first];rfl

theorem lettersCount (d k : Nat) (b : Bool) :
    (piece d k b).length=if b then 2*live d k else cold d k := by
  cases b
  · simp [piece,Choice.zeros]
  simp only [piece,↓reduceIte,letters,width,show pair.length=2 from rfl]

theorem unbroken (d k : Nat) (bs : Word) (h : bs≠[]) :
    (word d k bs).length>0 := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have s := sizes d k
    rw [word,List.flatMap_cons,List.length_append,lettersCount]
    split <;> omega

end Rule30.TrackSpool.Depth
