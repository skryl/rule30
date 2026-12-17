import Rule30.GridDelayMarker

/-!
Five adjacent ones on an otherwise blank line launch a closed
four-bit controller. There is an instruction every eight ticks.
Three adjacent highs in the moving frame identify exactly those
ticks. The four physical bits are at rays -3, -4, -12 and -13.
-/
namespace Rule30.Grid.DelayWord.Five
open HiddenTile (Strip)
open Ruler (frame)
open Receiver (evolved)

structure Bits where
  a : Bool
  b : Bool
  d : Bool
  e : Bool
deriving DecidableEq, Repr

def seed : Row := fun i => decide (-1≤i ∧ i≤3)
def zero : Bits := ⟨false,false,false,false⟩
def advance (s : Bits) : Bits :=
  ⟨!s.a,s.b ^^ s.a,s.d ^^ !(s.a && s.b),s.e ^^ !(s.d && (s.a || s.b))⟩

def phase : Nat → Bits
  | 0 => zero
  | n+1 => advance (phase n)

def upper (a b : Bool) : Nat :=
  if a then if b then 0x7dbe else 0x7d61 else if b then 0x7cb3 else 0x7c00

def pack (s : Bits) := 4*upper s.a s.b+2*s.d.toNat+s.e.toNat

def load (s : Bits) : Row := fun i =>
  if i< -13 then false else (pack s).testBit (i+13).toNat

def read (x : Row) : Bits := ⟨x (-3),x (-4),x (-12),x (-13)⟩
def Ready (x : Row) (s : Bits) := Strip x (-13) 17 (pack s) ∧ Pulse.Blank x 3

theorem short (s : Bits) : pack s<2^17 := by
  exact (show ∀ a b c d,pack ⟨a,b,c,d⟩<2^17 by decide) s.a s.b s.d s.e

theorem ready (s : Bits) : Ready (load s) s := by
  constructor
  · intro i l
    rw [load,if_neg (by omega),show ((-13:Int)+↑i+13).toNat=i by omega]
  intro i l
  rw [load,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short s)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem start : Ready seed zero := by
  constructor
  · intro i l
    have z : ∀ j : Fin 17,seed (-13+↑j.val)=(pack zero).testBit j.val := by decide
    exact z ⟨i,l⟩
  intro i l
  rw [seed,decide_eq_false (by omega)]

theorem edge : Center.Edge seed (-1) := by
  refine ⟨by decide,?_⟩
  intro i h;rw [seed,decide_eq_false (by omega)]

theorem holds {x : Row} {s : Bits} (h : Ready x s) : read x=s := by
  have g (i : Nat) (l : i<17) := h.1 i l
  change Bits.mk (x (-13+↑(10:Nat))) (x (-13+↑(9:Nat))) (x (-13+↑(1:Nat)))
    (x (-13+↑(0:Nat)))=s
  rw [g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  have q : ∀ a b c d,
      let p := pack ⟨a,b,c,d⟩
      Bits.mk (p.testBit 10) (p.testBit 9) (p.testBit 1) (p.testBit 0)=⟨a,b,c,d⟩ := by decide
  exact q s.a s.b s.d s.e

theorem block {x : Row} {s : Bits} (h : Ready x s) (n : Nat) :
    Strip x (-13) n (pack s) := by
  intro i _
  by_cases l : i<17
  · exact h.1 _ l
  rw [h.2 _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short s)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem view {x : Row} {s : Bits} (h : Ready x s) (t : Nat) :
    Strip (frame x t) (-13) 17 (evolved t (pack s)) := by
  have g := Receiver.cone (block h (17+2*t)) t
  rwa [Nat.add_sub_cancel] at g

theorem calculation (s : Bits) : evolved 8 (pack s)%2^17=pack (advance s) := by
  have q : ∀ a b c d,evolved 8 (pack ⟨a,b,c,d⟩)%2^17=
      pack (advance ⟨a,b,c,d⟩) := by decide +kernel
  exact q s.a s.b s.d s.e

theorem update {x : Row} {s : Bits} (h : Ready x s) : Ready (frame x 8) (advance s) :=
  ⟨(view h 8).trim (by decide) (calculation s),fun i k => Pulse.front h.2 _ _ k⟩

theorem forever (m : Nat) : Ready (frame seed (8*m)) (phase m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin,phase];exact start
  | succ m ih => rw [Nat.mul_succ,Ruler.add,phase];exact update ih

theorem register (m : Nat) : read (frame seed (8*m))=phase m := holds (forever m)

def mark (y : Row) := y (-1)=true ∧ y 0=true ∧ y 1=true

set_option maxHeartbeats 3200000 in
theorem table (s : Bits) (t : Fin 8) :
    let z := evolved t.val (pack s)
    (z.testBit 12=true ∧ z.testBit 13=true ∧ z.testBit 14=true) ↔ t.val=0 := by
  have f : ∀ a b c d,∀ u : Fin 8,
      let z := evolved u.val (pack ⟨a,b,c,d⟩)
      (z.testBit 12=true ∧ z.testBit 13=true ∧ z.testBit 14=true) ↔ u.val=0 := by
    decide +kernel
  exact f s.a s.b s.d s.e t

theorem marker (t : Nat) : mark (frame seed t) ↔ t%8=0 := by
  have h := view (forever (t/8)) (t%8)
  rw [←Ruler.add,Nat.add_comm (8*(t/8)),Nat.mod_add_div] at h
  change (frame seed t (-13+↑(12:Nat))=true ∧ frame seed t (-13+↑(13:Nat))=true ∧
    frame seed t (-13+↑(14:Nat))=true) ↔ _
  rw [h 12 (by decide),h 13 (by decide),h 14 (by decide)]
  exact table _ ⟨t%8,by omega⟩

theorem raw_marker (t : Nat) :
    (run seed t (↑t-1)=true ∧ run seed t (↑t)=true ∧ run seed t (↑t+1)=true) ↔ t%8=0 := by
  have h := marker t
  unfold mark frame at h
  rwa [show (-1:Int)+↑t=↑t-1 by omega,Int.zero_add,Int.add_comm 1] at h

end Rule30.Grid.DelayWord.Five
