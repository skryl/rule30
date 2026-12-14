import Rule30.WatchHeadRefundGuard

/-!
Slot one is reread by the immediately following allocation whenever
it was released. For any released i, the *next* scan at that ray
receives the one actually written there and reallocates the same slot.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free train readSlot writeSlot hits visits)
open HeadRates (shift)
open HeadContact (Train)
open HeadEquity (cross)
open Ruler (frame add)

def again (s : State) (i : Nat) : State := ⟨s.slots+2^i,0⟩

variable {x : Row} {r n i : Nat} {s : State}

theorem Machine.again (h : Machine x r n s) (e : s.gap=0)
    (p : 0<i) (l : i<free s.slots) :
    let t := 46*2^i
    let w := HeadRefund.again s i
    Machine (run x t) (r+t) n w ∧ free w.slots=i ∧
      w.slots.testBit i=false ∧ (turn w).slots.testBit i=true := by
  have g := h.lap e (2^(i-1))
  have d : 2*2^(i-1)=2^i := by rw [Nat.mul_comm,←Nat.pow_succ,show (i-1).succ=i by omega]
  rw [show 92*2^(i-1)=46*2^i by omega,d] at g
  have f := reallocate s l
  refine ⟨g,f,?_,?_⟩
  · have a := (HeadSlots.first (s.slots+2^i)).1
    rwa [f] at a
  change (turn ⟨s.slots+2^i,0⟩).slots.testBit i=true
  rw [g.valid.active rfl]
  dsimp only
  rw [f,if_pos rfl]

theorem Machine.reuse (h : Machine x r n s) (e : s.gap=0)
    (p : 0<i) (l : i<free s.slots) :
    let t := 46*2^i
    let a := frame (shift x r) 46
    let b := frame a t
    visits n a i ∧ readSlot n a i=false ∧ writeSlot n a i=true ∧
      (turn (turn s)).slots.testBit i=false ∧
      hits n b i ∧ readSlot n b i=writeSlot n a i ∧ writeSlot n b i=false ∧
      (∀ j,0<j → j<2^i → ¬visits n (frame a (46*j)) i) := by
  obtain ⟨g,q,_,_⟩ := h.again e p l
  have v := (h.scan e).2.1 i
  have k := (h.scan e).2.2.1 i p (Nat.le_of_lt l)
  have d := h.valid.final e i
  have z := (HeadSlots.first s.slots).2 i l
  rw [if_pos ⟨p,Nat.le_of_lt l⟩,z] at d
  rw [d,z] at k
  have c := (g.scan rfl).1
  have f := (g.row.lookup rfl).2.2.2.2.2 i (Nat.le_of_eq q.symm)
  dsimp only at c f v k ⊢
  rw [Int.natCast_add,←cross,←add,Nat.add_comm (46*2^i) 46,add,q] at c
  rw [Int.natCast_add,←cross,←add,Nat.add_comm (46*2^i) 46,add,(h.again e p l).2.2.1] at f
  have a := v.mpr (Nat.le_of_lt l)
  refine ⟨a,k.1,k.2,d,c,c.2.trans k.2.symm,f.2,?_⟩
  intro j u b
  rw [h.row.exactRow,←HeadSlots.one] at a ⊢
  have m := (train n).reuse (n:=s.phase+1) (i:=i) a
  have g := m.2.2 j u b
  rw [Train.phase_add] at g
  exact g

theorem Machine.immediate (h : Machine x r n s) (e : s.gap=0)
    (l : 1<free s.slots) :
    let y := shift x r
    s.slots.testBit 1=true ∧
    frame y 46 26=false ∧ frame y 50 26=true ∧
    (turn (turn s)).slots.testBit 1=false ∧
    free (turn (turn s)).slots=1 ∧ frame y 138 26=true ∧
    frame y 141 26=frame y 50 26 ∧ frame y 142 26=false ∧
    (turn (turn (turn s))).slots.testBit 1=true ∧
    (∀ k,1<k → (turn (turn (turn s))).slots.testBit k=
      (turn (turn s)).slots.testBit k) := by
  obtain ⟨_,_,a,d,_,c,f,_⟩ := h.reuse e (by decide) l
  have g := (h.again e (by decide) l).2.1
  have v : free (turn (turn s)).slots=1 := by rw [h.valid.two e];exact g
  have m := h.step
  have q := m.row.contact (i:=1) (by rw [(h.valid.issue e).2.2.1];omega)
  have k := h.step.step.step.row.contact (i:=1) (by
    rw [(h.step.step.valid.issue (by rw [h.valid.two e])).2.2.1,v];omega)
  have j := h.valid.advance.advance.active (by rw [h.valid.two e])
  have r1 := (oneRay n).2
  have d1 := (oneRay n).1
  have u := q.1
  have p := k.1
  rw [r1,(h.valid.issue e).2.2.1,decide_eq_false (by omega),
    Int.natCast_add,←cross] at u
  rw [r1,(h.step.step.valid.issue (by rw [h.valid.two e])).2.2.1,v,decide_eq_true rfl,
    Int.natCast_add,←cross,Int.natCast_add,←cross,Int.natCast_add,←cross,←add,←add] at p
  rw [a] at c
  rw [writeSlot,HeadContact.write,d1,←add] at a f
  rw [←add] at f
  rw [readSlot,HeadContact.probe,d1,if_neg (by decide),←add,←add] at c
  refine ⟨(HeadSlots.first _).2 _ l,u,a,d,v,p,c.trans a.symm,f,?_,?_⟩
  · rw [j,v,if_pos rfl]
  intro k hk
  rw [j,v,if_neg (by omega)]

end Rule30.HeadRefund
