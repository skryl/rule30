import Rule30.WatchHeadSlotsCycle

/-!
The price and bitmap decoder explain the numerical update. The
physical allocation is a nearest-one scan. At equality the written
flag lets the next scan cover exactly the occupied prefix and the
least unused slot. The scratch scan at a positive gap writes the
new stopping address for the following visit.
-/
namespace Rule30.HeadSlots
open HeadContact
open HeadRates (shift)
open Ruler (frame)
open HeadEquity (cross)

def readSlot (n : Nat) (x : Row) (i : Nat) := probe x 33 ((train n).distance i)
def writeSlot (n : Nat) (x : Row) (i : Nat) := write x 33 ((train n).distance i)
def hits (n : Nat) (x : Row) (i : Nat) := Stops x 33 ((train n).distance i)
def visits (n : Nat) (x : Row) (i : Nat) := Reaches x 33 ((train n).distance i)

variable {x : Row} {r n : Nat} {s : State}

theorem Engine.hit (h : Engine x r n s) : hits n (shift x r) s.gap := by
  obtain ⟨m,g⟩ := h.valid.factor
  rw [h.exactRow,g]
  exact (train n).stop _ _

theorem Engine.cover (h : Engine x r n s) (i : Nat) :
    visits n (shift x r) i ↔ i≤s.gap := by
  have a := h.hit
  rw [visits]
  constructor
  · intro u
    by_cases e : s.gap<i
    · have g := u _ (by have := ((train n).bounds s.gap).1;omega) ((train n).increasing e)
      rw [a.2] at g
      contradiction
    omega
  intro g
  by_cases e : i=s.gap
  · rw [e];exact a.1
  intro j pos b
  exact a.1 _ pos (Nat.lt_trans b ((train n).increasing (by omega)))

theorem Engine.contact (h : Engine x r n s) {i : Nat} (u : i≤s.gap) :
    let y := shift x r
    y ((train n).ray i)=decide (i=s.gap) ∧
    readSlot n y i=decide (i=s.gap) ∧ writeSlot n y i=decide (i≠s.gap) := by
  have z := (h.cover i).2 u
  rw [h.exactRow] at z ⊢
  obtain ⟨m,g⟩ := ((train n).scheduled _ i).1 z
  rw [g]
  have a := (train n).armed i m
  have e : readSlot n ((train n).phase (2^i*m)) i=decide (i=s.gap) := by
    have f := h.hit
    rw [h.exactRow,g] at f
    by_cases b : i=s.gap
    · rw [←b] at f
      rw [decide_eq_true b]
      exact f.2
    rw [decide_eq_false b]
    exact f.1 _ (by have := ((train n).bounds i).1;omega) ((train n).increasing (by omega))
  refine ⟨a.read.symm.trans e,e,?_⟩
  have w : writeSlot n ((train n).phase (2^i*m)) i=(!readSlot n ((train n).phase (2^i*m)) i) :=
    a.cycle.2.2
  rw [w,e]
  simp

theorem Engine.pass (h : Engine x r n s) {i : Nat} (e : s.gap=i+1) :
    let y := shift x r
    let z := frame y s.ticks
    s.ticks=46*2^i ∧ visits n y i ∧ readSlot n y i=false ∧
      writeSlot n y i=true ∧ hits n z i ∧ readSlot n z i=writeSlot n y i ∧
      ∀ k,0<k → k<2^i → ¬visits n (frame y (46*k)) i := by
  have p := (h.cover i).2 (by omega)
  have c := h.contact (i:=i) (by omega)
  dsimp only at c ⊢
  rw [decide_eq_false (by omega : ¬i=s.gap),decide_eq_true (by omega : i≠s.gap)] at c
  have a := h.step.hit
  rw [(h.valid.waiting (by omega)).2.1,e,Nat.add_sub_cancel,Int.natCast_add,←cross] at a
  refine ⟨by simp [State.ticks,State.blocks,e],p,c.2.1,c.2.2,a,a.2.trans c.2.2.symm,?_⟩
  intro k u l
  rw [h.exactRow] at p ⊢
  have t := (train n).reuse (n:=s.phase) (i:=i) p
  have d := t.2.2 k u l
  rw [Train.phase_add] at d
  exact d

theorem Engine.lookup (h : Engine x r n s) (e : s.gap=0) :
    let y := shift x r
    let z := frame y 46
    let j := free s.slots
    hits n y 0 ∧ writeSlot n y 0=false ∧ readSlot n z 0=writeSlot n y 0 ∧
      hits n z j ∧ (∀ i,visits n z i ↔ i≤j) ∧
      (∀ i,i≤j → readSlot n z i=(!s.slots.testBit i) ∧
        writeSlot n z i=s.slots.testBit i) := by
  have g := h.step
  obtain ⟨_,b,_,_⟩ := h.valid.issue e
  have p := h.hit
  have f := (h.contact (i:=0) (by omega)).2.2
  have t := g.hit
  have d := g.cover
  have c (i : Nat) (l : i≤free s.slots) := (g.contact (i:=i) (by omega)).2
  rw [e] at p
  rw [decide_eq_false (by omega : ¬0≠s.gap)] at f
  have m : shift (Rule30.run x s.ticks) ↑(r+s.ticks)=frame (shift x r) 46 := by
    rw [Int.natCast_add,←cross,show s.ticks=46 by simp [State.ticks,State.blocks,e]]
  rw [m,b] at t
  have l := h.valid.limit
  dsimp only
  refine ⟨p,f,?_,t,?_,?_⟩
  · have z := (c 0 (by omega)).1
    rw [m,b,decide_eq_false (by omega)] at z
    exact z.trans f.symm
  · intro i
    rw [←m,d,b]
  intro i hi
  have v := c i hi
  rw [m,b] at v
  rw [v.1,v.2]
  by_cases q : i=free s.slots
  · simp [q,(first _).1]
  simp [q,(first s.slots).2 i (by omega)]

end Rule30.HeadSlots
