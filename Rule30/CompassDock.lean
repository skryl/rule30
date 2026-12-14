import Rule30.CompassPort

/-!
The branch words reach the two moving counter signals after 29 or
28 ticks. Both move through one and the same translated stock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

dispatchCutCertificate toWest 124093121361726798 169898405276136246 0 1 0 57 29 40 29 6 11 67874500368965083586 60 16

dispatchCutCertificate toEast 2018669614290741 49792153722001817 0 1 0 51 28 40 28 0 1 0 60 16

def formBit (b : Bool) := form b.toNat

def width (b : Bool) : Nat := if b then 31 else 37
def ticks (b : Bool) : Nat := if b then 28 else 29
def exitWidth (b : Bool) : Nat := if b then 15 else 25
def pattern (b : Bool) : Nat := if b then toEast_word else toWest_word
def drive (b : Bool) : Nat := if b then toEast_drive else toWest_drive

def branch (b : Bool) : Nat := if b then 3671 else 3526

def tip (b : Bool) (y : Row) : Prop :=
  (∀ i : Nat, i<8 → y i=(240:Nat).testBit i) ∧
  ∀ i : Nat, i<12 → y (8+i)=(branch b).testBit i

def dock (y : Row) : Row := fun j => if j<0 then stock 57 j else y j

theorem agreement (b : Bool) : Route ⟨0,1,0⟩ (formBit b).group
    (width b+20) (exitWidth b) (pattern b) (drive b) (ticks b) := by
  cases b
  · exact toWest
  · exact toEast

private theorem stockBits (b : Bool) (i : Fin (width b)) :
    (pattern b).testBit i.val=stock 57 (-↑(width b)+i.val) := by
  cases b <;> decide +revert +kernel

private theorem portBits (b : Bool) :
    LowEq (pattern b >>> width b) 240 8 ∧
    LowEq (pattern b >>> (width b+8)) (branch b) 12 := by
  cases b <;> decide +kernel

private theorem columns (b : Bool) (t : Fin (ticks b)) (i : Fin 2) :
    (drive b).testBit (2*t.val+i.val)=stock (57+t.val) (-↑(width b)+i.val) := by
  cases b <;> decide +revert +kernel

private theorem layout (b : Bool) :
    LowEq (evolve (pattern b) (ticks b)) (formBit b).word (formBit b).span ∧
    (formBit b).span≤exitWidth b ∧ Aligned (formBit b) (57+ticks b) (-↑(width b)) := by
  cases b <;> unfold Aligned <;> decide +kernel

variable {b : Bool} {y : Row}

theorem tip.install (h : tip b y) :
    Mark ⟨0,1,0⟩ (width b+20) (pattern b) (dock y) (-↑(width b)) := by
  refine ⟨?_,⟨0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩⟩
  intro i hi
  by_cases lo : i<width b
  · rw [dock,if_pos (by omega),stockBits b ⟨i,lo⟩]
  rw [dock,if_neg (by omega)]
  by_cases mid : i<width b+8
  · rw [show -(↑(width b):Int)+i=↑(i-width b:Nat) by omega,h.1 _ (by omega),
        ← (portBits b).1.read _ (by omega),Nat.testBit_shiftRight,
        show width b+(i-width b)=i by omega]
  rw [show -(↑(width b):Int)+i=8+↑(i-(width b+8):Nat) by omega,h.2 _ (by omega),
     ← (portBits b).2.read _ (by omega),Nat.testBit_shiftRight,
     show width b+8+(i-(width b+8))=i by omega]

private theorem attained {x : Row} {j : Int}
    (h : Mark (formBit b).group (exitWidth b) (evolve (pattern b) (ticks b)) x j) :
    Head (formBit b) x j := by
  refine ⟨fun i hi => (h.1 i (Nat.lt_of_lt_of_le hi (layout b).2.1)).trans
    ((layout b).1.read _ hi),?_⟩
  cases b
  · exact h.2
  · exact ⟨0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem tip.arrive (h : tip b y) :
    Lane (formBit b) (frame (dock y) (ticks b)) (57+ticks b) (-↑(width b)) ∧
    Clean (dock y) 57 (ticks b) (-↑(width b)) := by
  obtain ⟨last,trace⟩ := agreement b _ _ h.install
  have edge (t : Nat) (lt : t<ticks b) (i : Nat) (lo : i<2) :
      frame (dock y) t (-↑(width b)+i)=stock (57+t) (-↑(width b)+i) := by
    rw [trace _ lt _ lo,Nat.testBit_shiftRight,columns b ⟨t,lt⟩ ⟨i,lo⟩]
  have lower (t : Nat) (le : t≤ticks b) (j : Int) (lo : j< -↑(width b)) :
      frame (dock y) t j=stock (57+t) j := by
    induction t generalizing j with
    | zero => rw [origin,dock,if_pos (by omega)]
    | succ t ih =>
      have prev (k : Int) (hk : k< -↑(width b)+2) :
          frame (dock y) t k=stock (57+t) k := by
        by_cases low : k< -↑(width b)
        · exact ih (by omega) _ low
        have d := edge t (by omega) (k+width b).toNat (by omega)
        rwa [show -↑(width b)+↑(k+width b).toNat=k by omega] at d
      rw [add,tick,prev _ (by omega),prev _ (by omega),prev _ (by omega),
        ← Nat.add_assoc,stock.next]
  constructor
  · refine ⟨(layout b).2.2,attained last,fun j lo => ?_⟩
    simp [lower _ (Nat.le_refl _) j lo]
  · intro t lt j lo
    by_cases low : j< -↑(width b)
    · exact lower _ (by omega) j low
    have d := edge t lt (j+width b).toNat (by omega)
    rwa [show -↑(width b)+↑(j+width b).toNat=j by omega] at d

theorem tip.lane (h : tip b y) :
    Lane (formBit b) (frame (dock y) 808) (57+808) (gap b.toNat-930) ∧
    Clean (dock y) 57 808 (gap b.toNat-930) := by
  obtain ⟨l,c⟩ := h.arrive
  cases b
  · obtain ⟨g,d⟩ := Lane.left l 19
    rw [← add] at g
    exact ⟨g,c.join d (by decide)⟩
  · obtain ⟨g,d⟩ := Lane.right l 78
    rw [← add] at g
    exact ⟨g,c.join d (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Port
