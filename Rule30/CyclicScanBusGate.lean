import Rule30.CyclicScanBusDrain

/-! A free binary operation with its own literal pin, live input and fresh
output register. The first write takes 12 ticks and the handoff 4 more. -/
namespace Rule30.CyclicScan.Bus
open ForwardLoom.Braid
set_option Elab.async false

abbrev Op := Key × Bool
abbrev Entry := Vote.Ready

def west (j : Int) (f : Key) (y : Row) :=
  (gate f true).load (view (outlet true (j-10) y) (j-18))

def lay (j : Int) (p : Op) (y : Row) : Row := fun i =>
  if i<j-8 then west j p.1 y (i-(j-8))
  else (18+p.2.toNat).testBit (i-(j-8)).toNat

theorem pins : ∀ b e : Bool, let q := State.word ⟨e,true,false,b⟩
    q.testBit 0=b ∧ q.testBit 7=false ∧ q.testBit 8=e ∧
    (∀ i : Fin 7, q.testBit i.val=(18+b.toNat).testBit i.val) := by decide +kernel

theorem low (j : Int) (p : Op) (y : Row) : lay j p y (j-1)=false := by
  rw [lay,if_neg (by omega),show (j-1-(j-8)).toNat=7 by omega]
  cases p.2 <;> decide

variable {j : Int} {p : Op} {x y : Row} {e : Bool}

theorem Entry.block (h : Entry x j (lay j p y) e) :
    Block (view x (j-8)) ⟨e,true,false,p.2⟩ := by
  intro i a
  rw [Int.zero_add,view]
  have b := pins p.2 e
  by_cases k : i<7
  · rw [h.1 _ (by omega),lay,if_neg (by omega),
      show (j-8+↑i-(j-8)).toNat=i by omega]
    exact b.2.2.2 ⟨i,k⟩
  rcases show i=7 ∨ i=8 by omega with rfl|rfl
  · rw [show j-8+↑(7:Nat)=j-1 by omega,h.2.1,b.2.1]
  rw [show j-8+↑(8:Nat)=j by omega,h.2.2,b.2.2.1]

theorem Entry.pin (h : Entry x j (lay j p y) e) : x (j-8)=p.2 := by
  have a := h.block 0 (by decide)
  simp only [view,Int.zero_add,Int.natCast_zero,Int.add_zero,(pins _ _).1] at a
  exact a.symm

theorem Entry.write (h : Entry x j (lay j p y) e) :
    (∀ i<j-18, run x 12 i=outlet true (j-10) y i) ∧
    Block (view (run x 12) (j-10-8)) ⟨evaluate p.1 e p.2,true,false,true⟩ := by
  have w : Routing.Op.LeftEq (view x (j-8)) (west j p.1 y) := by
    intro i l
    rw [view,h.1 _ (by omega),lay,if_pos (by omega),show j-8+i-(j-8)=i by omega]
  unfold west at w
  obtain ⟨u,b⟩ := compute w h.block
  have a : operate (view x (j-8))=view (run x 12) (j-10-8) := by
    rw [operate,view_run]
    funext i
    simp only [view]
    congr 1
    omega
  rw [a] at b u
  refine ⟨?_,b⟩
  intro i l
  have v := u (i-(j-18)) (by omega)
  rwa [view,view,show j-10-8+(i-(j-18))=i by omega,show j-18+(i-(j-18))=i by omega] at v

theorem Entry.fresh (h : Entry x j (lay j p y) e) :
    run x 12 (j-10)=evaluate p.1 e p.2 := by
  have a := h.write.2 8 (by decide)
  rw [Int.zero_add,view,show j-10-8+↑(8:Nat)=j-10 by omega,(pins _ _).2.2.1] at a
  exact a.symm

theorem Entry.next (h : Entry x j (lay j p y) e) (r : y (j-14-1)=false) :
    Entry (run x 16) (j-14) y (evaluate p.1 e p.2) := by
  obtain ⟨u,b⟩ := h.write
  obtain ⟨v,c⟩ := drain b (fun i l => u i (by omega))
  rw [show j-10-4=j-14 by omega] at v c
  rw [show (16:Nat)=12+4 by decide,run_add]
  exact ⟨fun i l => v _ (by omega),(v _ (by omega)).trans r,c⟩

end Rule30.CyclicScan.Bus
