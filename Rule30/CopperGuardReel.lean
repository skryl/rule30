import Rule30.CopperGuardReedDock
import Rule30.CopperDartFlight
/-! A two-symbol feed for Reed. The western input is !b. At the first
miss the same seven-bit plate reappears eleven ticks later with !a.
The two layouts account for the parity of the original gap. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

def delay (e : Bool) : Nat := 8+e.toNat
def width (e : Bool) : Nat := 2*delay e+2
def guide (e : Bool) : Nat := if e then 129137 else 1918
def raw (e a b : Bool) : Nat :=
  guide e + ((!b).toNat <<< (16+e.toNat)) + (a.toNat <<< (17+2*e.toNat))
def bundle (e a : Bool) (q : Nat) := join 1 (width e) (raw e a true) q
def strip (e a : Bool) (q : Nat) := join 1 18 0x45a4 (evolve (bundle e a q) (delay e))
def result (e a : Bool) (q : Nat) := evolve (strip e a q) 11 % 256

def Ready (x : Row) (A : Int) (e a b : Bool) :=
  Has x (A-↑(delay e)) (width e) (raw e a b) ∧ Head (run x (delay e)) A

variable {x : Row} {A : Int} {e a b : Bool}

theorem firstValue (h : Ready x A e a b) : run x (delay e) A=(!b) := by
  have z : ∀e a b : Bool,(evolve (raw e a b) (delay e)).testBit 0=(!b) :=
    by decide +kernel
  have q := h.1.after (delay e) (m:=1) (by unfold width;omega) 0 (by decide)
  rw [z] at q
  simpa using q.symm

theorem lead (h : Head x A) : Has x (A-18) 18 0x45a4 := by
  have z : ∀i : Fin 18,(0x45a4:Nat).testBit i.val=
      if i.val<11 then bit (108+↑i.val) else (8:Nat).testBit (i.val-11) :=
    by decide +kernel
  intro i l
  rw [z ⟨i,l⟩]
  dsimp only
  split
  · rw [h.1 _ (by omega),show 119+(A-18+↑i-(A-7))=108+↑i by omega]
  rw [←h.2,word_bit _ _ (by omega),show A-7+↑(i-11:Nat)=A-18+↑i by omega]

theorem tail (h : Ready x A e a true) :
    ∃q : Fin 1024,Has (run x (delay e)) (A-18) 30 (strip e a q.val) := by
  let j := A-↑(delay e)+↑(width e)
  let q := word x j 10
  have r : Has x j 10 q := fun _ u => word_bit x j u
  have c := (h.1.append r).after (delay e) (m:=12) (by unfold width;omega)
  rw [Int.sub_add_cancel] at c
  refine ⟨⟨q,short x j 10⟩,(lead h.2).append (m:=12) (b:=evolve (bundle e a q) (delay e)) ?_⟩
  rw [show (A-18+↑(18:Nat))=A by omega]
  exact c

set_option maxHeartbeats 4500000 in
private theorem finite : ∀e a : Bool,∀q : Fin 1024,
    result e a q.val=8+128*(!a).toNat := by decide +kernel

theorem back (h : Ready x A e a true) :
    word (run (run x (delay e)) 11) (A-7) 8=8+128*(!a).toNat := by
  obtain ⟨q,f⟩ := tail h
  have u := f.after 11 (m:=8) (by decide)
  rw [show (A-18+↑(11:Nat))=A-7 by omega] at u
  rw [←finite e a q]
  apply Nat.eq_of_testBit_eq
  intro i
  unfold result
  rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow]
  by_cases l : i<8
  · rw [decide_eq_true l,Bool.true_and,word_bit _ _ l,u i l]
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Copper.GuardReel
