import Rule30.PentaInputLab

/-! A Tern flag is the literal source cell at the end of the
eight-tick measurement, on one continuing driven source film. -/
namespace Rule30.Penta.Slant.Difference.Input.Lab
open Tern (Label Points Wired ticks offset judge script flag)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q))

def route : Line where
  size := ticks p S
  phase := Tern.offset S (judge p)
  large := by unfold ticks Tern.span;omega

theorem within : Tern.offset S (judge p)<ticks p S := by
  unfold Tern.offset ticks Tern.span
  have e : (Tern.front (judge p).state).length=4 := rfl
  omega

variable (f : Points Q)

def words (k : Nat) := script p S (f k).2
def controls : Bits := fun k =>
  (words p S f (k/ticks p S))[k%ticks p S]?.getD false

theorem command (j i : Nat) (l : i<ticks p S) :
    controls p S f (ticks p S*j+i)=(words p S f j)[i]?.getD false := by
  rw [controls,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem length (j : Nat) : (words p S f j).length=ticks p S := Tern.cadence _ _ _

def clocked := field (f 0).1 (controls p S f)

theorem part (k i : Nat)
    (b : base (f 0).1 (controls p S f) (ticks p S*k)=(f k).1)
    (l : i≤ticks p S) :
    base (f 0).1 (controls p S f) (ticks p S*k+i)=
      Drum.runBits (f k).1 ((words p S f k).take i) := by
  induction i with
  | zero => rw [Nat.add_zero,b,List.take_zero];rfl
  | succ i ih =>
    have t : i<(words p S f k).length := by rw [length];omega
    rw [show ticks p S*k+(i+1)=ticks p S*k+i+1 by omega,base,ih (by omega),
      command _ _ _ _ _ (by omega),List.getElem?_eq_getElem t,
      List.take_succ_eq_append_getElem t,Drum.runBits,Drum.runBits,Cord.plain,Cord.plain,
      List.map_append,Cord.play_append]
    rfl

variable {p S f} {s : Two.Config Q}

theorem beginning (h : Wired p S s f) (k : Nat) :
    base (f 0).1 (controls p S f) (ticks p S*k)=(f k).1 := by
  induction k with
  | zero => rw [Nat.mul_zero];rfl
  | succ k ih =>
    rw [Nat.mul_succ,part _ _ _ _ _ ih (Nat.le_refl _),List.take_of_length_le
      (Nat.le_of_eq (length p S f k))]
    have u := h.advance k
    simp only [Tern.out,Tern.circuit] at u
    unfold words
    exact u.symm

theorem raw (h : Wired p S s f) (k : Nat) :
    clocked p S f ((route p S).send k) ((route p S).source k)=flag p S f k := by
  rw [clocked,Line.send,show (route p S).source k=site ((route p S).block k) by rfl,
    tap,show (route p S).block k=ticks p S*k+Tern.offset S (judge p) by rfl,
    part _ _ _ _ _ (beginning h k) (Nat.le_of_lt (within _ _)),
    command _ _ _ _ _ (within _ _)]
  simp only [Drum.runBits,flag,Tern.out,Tern.circuit,Cord.record,words]

def bits (p : Program Q) (S : List (Label Q)) (f : Points Q) : Bits := fun k =>
  clocked p S f ((route p S).send k) ((route p S).source k)

theorem supplied (h : Wired p S s f) : bits p S f=flag p S f := funext (raw h)

theorem board (h : Wired p S s f) (k : Nat) :
    (route p S).board (bits p S f) ((route p S).admit k) 179=flag p S f k :=
  ((route p S).contact _ k).trans (raw h k)

end Rule30.Penta.Slant.Difference.Input.Lab
