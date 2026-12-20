import Rule30.TrackSpoolQuotientDelayLine

/-!
Disjoint cold sections, installed without prefix-dependent edits or
inverse propagation into the receiver. The only launch is a fixed high
pulse. It enters an empty NAND plate to create the standard input port.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open Ruler (frame)

def fill (x : Row) (j : Int) (p : Nat) (b : Bool) : Row := fun i =>
  if j-2472≤i ∧ i<j then (Nand.slab b p).testBit (i-(j-2472)).toNat else x i

def addSlot (x : Row) (j : Int) (p k : Nat) (b : Bool) :=
  fill (Tally.patch x (j-2472) (p+16) (.sample::Tally.program (rail k))) j p b

def mount (x : Row) (j : Int) (p : Nat) : Code → Row
  | [] => x
  | (k,b)::v => addSlot (mount x (j-↑(space k)) (p+phase k) v) j p k b

def boot (x : Row) (j : Int) : Row :=
  fill (fun i => if j+2472≤i then State.high.code.testBit (i-(j+2472)).toNat else x i)
    (j+2472) 30 false

def load (x : Row) (j : Int) (v : Code) := boot (mount x j 46 v) j

variable {x y : Row} {j : Int} {p k : Nat} {b : Bool} {v : Code}

theorem filled (x : Row) (j : Int) (p : Nat) (b : Bool) : Nand.Stock (fill x j p b) j p b := by
  intro n l
  rw [fill,if_pos (by omega),show (j-2472+↑n-(j-2472)).toNat=n by omega]

theorem installed (x : Row) (j : Int) (p k : Nat) (b : Bool) :
    Slot (addSlot x j p k b) j p k b := by
  refine ⟨filled _ _ _ _,(Tally.installed x _ _ _).congr ?_⟩
  intro i l
  rw [addSlot,fill,if_neg (by omega)]

theorem clear (x : Row) (j : Int) (p k : Nat) (b : Bool) (i : Int)
    (l : i<j-↑(space k) ∨ j≤i) : addSlot x j p k b i=x i := by
  unfold space at l
  rw [addSlot,fill,if_neg (by omega)]
  apply Tally.untouched
  rw [Tally.width,Tally.length,rail,List.length_replicate,show Tally.Section.sample.size=1194 by rfl]
  omega

theorem Slot.congr (s : Slot x j p k b)
    (e : ∀i,i<j → x i=y i) : Slot y j p k b := by
  refine ⟨?_,s.2.congr (fun i l => e i (by omega))⟩
  intro i l
  rw [←e _ (by omega)]
  exact s.1 i l

theorem Placed.congr (s : Placed x j p v)
    (e : ∀i,i<j → x i=y i) : Placed y j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [Placed] at s ⊢
    exact ⟨s.1.congr e,ih s.2 (fun i l => e i (by omega))⟩

theorem mounted (x : Row) (j : Int) (p : Nat) (v : Code) :
    Placed (mount x j p v) j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [Placed,mount]
    exact ⟨installed _ _ _ _ _,(ih _ _).congr (fun i l => (clear _ _ _ _ _ i (.inl l)).symm)⟩

theorem west (x : Row) (j : Int) (p : Nat) (v : Code) (i : Int)
    (l : i<j-↑(width v)) : mount x j p v i=x i := by
  induction v generalizing j p with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [width] at l
    rw [mount,clear _ _ _ _ _ i (.inl (by omega))]
    exact ih _ _ (by omega)

theorem lower (x : Row) (j : Int) (i : Int) (l : i<j) : boot x j i=x i := by
  rw [boot,fill,if_neg (by omega),if_neg (by omega)]

theorem start (x : Row) (j : Int) : Pulse (boot x j) j 46 1854 := by
  have h : Nand.Port (boot x j) (j+2472) false := by
    refine ⟨?_,?_,by decide⟩
    · intro i l;change i<0 at l;omega
    rw [show Nand.lag false=0 by rfl,Ruler.origin]
    intro i l
    rw [boot,fill,if_neg (by omega),if_pos (by omega),
      show (j+2472+↑i-(j+2472)).toNat=i by omega]
    rfl
  obtain ⟨a,c⟩ := h.step (d:=false) (filled _ _ _ _)
  rw [Int.add_sub_cancel] at a c
  refine ⟨?_,?_,by decide⟩
  · intro i l
    by_cases e : i<1854
    · exact c i e
    have f := a.1 (i-1854) (by change i-1854<22;omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at f
    exact f.rephase (by omega)
  rw [Ruler.add]
  exact a.2.1

theorem loaded (x : Row) (j : Int) (v : Code) :
    Pulse (load x j v) j 46 1854 ∧ Placed (load x j v) j 46 v :=
  ⟨start _ _,(mounted _ _ _ _).congr (fun i l => (lower _ _ i l).symm)⟩

theorem intact (x : Row) (j : Int) (v : Code) (i : Int) (l : i<j-↑(width v)) :
    load x j v i=x i := (lower _ _ _ (by omega)).trans (west x j 46 v i l)

theorem quiet (x : Row) (j : Int) (v : Code) (i : Int) (l : j+2521≤i) :
    load x j v i=false := by
  have e : State.high.code%2^49=State.high.code := by decide
  rw [load,boot,fill,if_neg (by omega),if_pos (by omega),←e,Nat.testBit_mod_two_pow,
    decide_eq_false (by omega),Bool.false_and]

end Rule30.TrackSpool.Quotient.Delay
