import Rule30.DoubleRelayBobbinTrackRetryAnswer
import Rule30.CompassQueueDiagonalSerial

/-! Read a generated head at one permanently fixed laboratory
site. The two dates depend only on the program and command number.
A shifted clock replaces reconstruction of the row or future ray.
The phase uses just the elapsed strobe count modulo 2^(j+3). -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column column position)
set_option Elab.async false

def phase (j u : Nat) := 2^j + 2^(j+3) - u % 2^(j+3)

theorem phase_bound (j u : Nat) : 2^j<phase j u ∧ phase j u≤9*2^j := by
  have := Nat.mod_lt u (Nat.two_pow_pos (j+3))
  unfold phase
  rw [Nat.pow_add,show (2:Nat)^3=8 by rfl] at *
  omega

theorem balance {j u a i b : Nat} {w : Word}
    (h : a+u=Queue.launch j w) (g : 2^j*Queue.body w=2^i*b) :
    a+2^(j+3)*(u/2^(j+3)+1)=phase j u+2^i*b := by
  have v := Nat.div_add_mod u (2^(j+3))
  have := Nat.mod_lt u (Nat.two_pow_pos (j+3))
  rw [Queue.formula,Nat.mul_succ,g] at h
  have h2 := Nat.two_pow_pos j
  rw [Nat.mul_succ,phase];omega

def seat (g : Nat) (x : Row) : Row := fun i => x (i- -↑g)

variable (p : CTS.Program) (offset : Nat)
local notation "Q" => Queue.panel p

def tick (i : Nat) := offset + Queue.Diagonal.date p i

theorem index_at (i : Nat) :
    -(↑(tick p offset i):Int)- -↑offset=(Q).tap i := by
  have := position p i
  unfold tick
  omega

def expected (i m : Nat) := column (seat offset ((Q).stream m)) (tick p offset i)

def compareAt (C : Column) (i m : Nat) := C (tick p offset i) ^^ expected p offset i m

def inspect (C : Column) (j u : Nat) : Option Bool :=
  let m := phase j u
  if compareAt p offset C (j+1) m then some true
  else if compareAt p offset C (j+2) m then some false else none

def atSite (C : Column) (j elapsed : Nat) : Option Bool :=
  inspect p offset C j (elapsed/(Q).P)

theorem compare {j u a i b : Nat} {w : Word}
    (h : a+u=Queue.launch j w) (g : 2^j*Queue.body w=2^i*b) (l : i<j+3) :
    compareAt p offset (column (seat offset ((Q).stream a))) i (phase j u)=decide (b%2=1) := by
  have common (x : Int) (z : (Q).tap i≤x) :
      (Q).stream a x=(Q).stream (phase j u+2^i*b) x := by
    rw [←balance h g]
    exact ((Q).periodic _ _ _ _ (Int.lt_of_lt_of_le ((Q).decreasing l) z)).symm
  have east (x : Int) (z : x> -↑(tick p offset i)) :
      seat offset ((Q).stream a) x=seat offset ((Q).stream (phase j u)) x := by
    have y := index_at p offset i
    have r : (Q).tap i<x- -↑offset := by omega
    exact (common _ (Int.le_of_lt r)).trans ((Q).periodic _ _ _ _ r)
  rw [compareAt,expected,Queue.Diagonal.intercept _ east,seat,seat,index_at,
    common _ (Int.le_refl _),(Q).stride]
  cases ((Q).stream (phase j u) ((Q).tap i)) <;> cases decide (b%2=1) <;> rfl

theorem head {j u a : Nat} {w : Word} (h : a+u=Queue.launch j w) :
    inspect p offset (column (seat offset ((Q).stream a))) j u=w.head? := by
  simp only [inspect]
  cases w with
  | nil =>
    have g (i : Nat) : 2^j*Queue.body []=2^i*0 := by simp [Queue.body]
    rw [compare p offset h (g (j+1)) (by omega),compare p offset h (g (j+2)) (by omega)]
    rfl
  | cons c w =>
    have g : 2^j*Queue.body (c::w)=2^(j+1)*(2+c.toNat+4*Queue.body w) := by
      rw [Queue.body,Nat.pow_succ,Nat.mul_assoc]
      congr 1
      omega
    rw [compare p offset h g (by omega)]
    cases c
    · have z : 2^j*Queue.body (false::w)=2^(j+2)*(1+2*Queue.body w) := by
        rw [g,Nat.pow_succ _ (j+1),Nat.mul_assoc]
        congr 1
        simp;omega
      rw [compare p offset h z (by omega),decide_eq_false (by simp;omega :
        ¬(2+false.toNat+4*Queue.body w)%2=1),decide_eq_true (by omega :
        (1+2*Queue.body w)%2=1)]
      rfl
    rw [decide_eq_true (by simp;omega : (2+true.toNat+4*Queue.body w)%2=1)]
    rfl

theorem atSite_correct {j u a : Nat} {w : Word} (h : a+u/(Q).P=Queue.launch j w) :
    atSite p offset (column (seat offset ((Q).stream a))) j u=w.head? := head p offset h

theorem only_two {C D : Column} {j u : Nat} (a : C (tick p offset (j+1))=D (tick p offset (j+1)))
    (b : C (tick p offset (j+2))=D (tick p offset (j+2))) :
    atSite p offset C j u=atSite p offset D j u := by
  simp only [atSite,inspect,compareAt,a,b]

def sample (C : Column) (j elapsed : Nat) : Option Bool := atSite p 0 C j elapsed

theorem correct {j u a : Nat} {w : Word} (h : a+u/(Q).P=Queue.launch j w) :
    sample p (column ((Q).stream a)) j u=w.head? := by
  have f : seat 0 ((Q).stream a)=(Q).stream a := by funext i;simp [seat]
  rw [sample,←f]
  exact head p 0 h

theorem sparse {C D : Column} {j u : Nat} (a : C (Queue.Diagonal.date p (j+1))=D (Queue.Diagonal.date p (j+1)))
    (b : C (Queue.Diagonal.date p (j+2))=D (Queue.Diagonal.date p (j+2))) :
    sample p C j u=sample p D j u := only_two p 0 (by simpa [tick]) (by simpa [tick])

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
