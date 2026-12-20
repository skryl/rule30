import Rule30.TrackSpoolQuotientDelayCounter

/-!
Use the same twelve cells as the direct four-bit output. A blank
half-line beyond them supplies every higher place. No required
precision appears in the prepared material.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Time
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

def index (A : Nat) : Fin 32 := ⟨Digits.offset A / 34 % 32,by omega⟩
def word (k : Fin 32) := Digits.clock (34*k.val+6)
def start (k : Fin 32) : Arithmetic.Tape := fun i =>
  if i<12 then (word k).testBit (11-i) else false
def endCell (k : Fin 32) :=
  if (word k).testBit 0 then 11 else if (word k).testBit 1 then 10 else 9

theorem checked : ∀k : Fin 32,
    start k (endCell k)=true ∧ ∀i : Fin 12, endCell k<i.val → start k i.val=false := by
  decide +kernel

theorem last (A : Nat) : Accumulator.Front (start (index A)) (endCell (index A)) := by
  obtain ⟨r,s⟩ := checked (index A)
  refine ⟨r,?_⟩
  intro i hi
  by_cases l : i<12
  · exact s ⟨i,l⟩ hi
  rw [start,if_neg l]

def dial (A : Nat) := register (last A)
def phase (A : Nat) := delay (start (index A)) A
def recover (A n : Nat) (raw : Arithmetic.Tape) := (dial A).decode (phase A) raw n

variable {x : Row} {j : Int} {A d : Nat}

theorem setup (e : ∀i,i<j → x i=Digits.install (fun _ => false) j A i)
    (p : (24+A)%34=18) : west x j=start (index A) := by
  have a : Digits.offset A=34*(index A).val+6 := by
    unfold index Digits.offset
    dsimp
    omega
  funext i
  rw [west,e _ (by omega),Digits.install,start]
  by_cases g : i<12
  · rw [if_pos (by omega),if_pos g,word,←a,
      show (j-1-↑i-(j-12)).toNat=11-i by omega]
  rw [if_neg (by omega),if_neg g]

theorem at_pulse (h : Bridge.Arrival x j 24 .low (A+3060*d))
    (e : ∀i,i<j → x i=Digits.install (fun _ => false) j A i) :
    west (frame x (A+3060*d)) j=phase A ((dial A).state d) := by
  have a := h.2.2
  change (24+(A+3060*d))%34=18 at a
  rw [physical h.1,setup e (by omega)]
  exact (value _ _ _).symm

theorem read (h : Bridge.Arrival x j 24 .low (A+3060*d))
    (e : ∀i,i<j → x i=Digits.install (fun _ => false) j A i) (n : Nat) :
    recover A n (west (frame x (A+3060*d)) j)=d%2^n := by
  rw [at_pulse h e]
  exact (dial A).read (delay:=phase A) ((lawful _).comp (law A)) _ _ _ (fun _ _ => rfl)

theorem sparse (A n : Nat) {y z : Arithmetic.Tape}
    (h : ∀i<n,y ((dial A).tap i)=z ((dial A).tap i)) :
    recover A n y=recover A n z := by
  unfold recover
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Odometer.Clock.decode,Odometer.Clock.decode,
      ih (fun _ l => h _ (by omega)),h k (by omega)]

theorem bounded (A i : Nat) : (dial A).tap i≤11+6120*2^i := by
  have h : (dial A).tap i≤endCell (index A)+2*(3060*2^i) := (dial A).bounded i
  have s : endCell (index A)≤11 := by unfold endCell;split <;> first | decide | split <;> decide
  omega

end Rule30.TrackSpool.Quotient.Delay.Time
