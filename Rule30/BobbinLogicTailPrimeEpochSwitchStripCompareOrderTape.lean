import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderSlots

/-! Prescribe only the western pulses. Neither the incoming bit
nor the value computed at any comparison enters this compiler.
One instruction hands the exact remaining tape to the next pair. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order
open Carrier (Agree ray)
open Commands (Op)

def shift (x : Row) (i : Int) : Row := fun j => x (i+j)

def scan (x : Row) : Four := (x 1,x 2,x 3,x 4)

def head (x : Row) : Op := (x (-1),x 0)

def lay (xs : List Op) (y : Row) := xs.foldr Commands.undo y

def wall (j : Int) := (0x7a6:Nat).testBit ((-j)%14).toNat

def terminal : Row := fun j =>
  if -14<j then (0x2a7c:Nat).testBit (-j).toNat else wall j

def tape : List Cell → Row
  | [] => terminal
  | c::cs => lay c.program (shift (tape cs) (-2))

def valid (x : Row) (cs : List Cell) (q : Bool) :=
  Agree 0 x (tape cs) ∧ loaded q (scan x)

def advance (x : Row) (c : Cell) := shift (ray x c.ticks) 2

theorem front {x y : Row} {u : Op} (h : Agree 0 x (Commands.undo u y)) :
    head x=u := by
  rw [head,h _ (by decide),h _ (by decide)]
  exact Commands.prepared u y 0

theorem initialPair (cs : List Cell) : head (tape cs)=(false,false) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    obtain ⟨xs,g⟩ := starts c
    rw [tape,g,lay,List.foldr_cons]
    exact front (fun _ _ => rfl)

theorem nextCells (x : Row) : scan (ray x 1)=step (scan x) (head x) := by
  rw [scan,Carrier.advance,Carrier.advance,Carrier.advance,Carrier.advance]
  rfl

theorem firstTick {x y : Row} {u : Op} (h : Agree 0 x (Commands.undo u y)) :
    Agree 0 (ray x 1) y :=
  fun j l => (h.after 1 j l).trans (Commands.advance_undo u y j l)

theorem read {x y : Row} {xs : List Op} (h : Agree 0 x (lay xs y)) :
    Agree 0 (ray x xs.length) y ∧
      scan (ray x xs.length)=xs.foldl step (scan x) := by
  induction xs generalizing x with
  | nil =>
    have g : ray x 0=x := by funext i;simp [ray,Rule30.run]
    rw [List.length_nil,g]
    exact ⟨h,rfl⟩
  | cons u xs ih =>
    change Agree 0 x (Commands.undo u (lay xs y)) at h
    obtain ⟨f,g⟩ := ih (firstTick h)
    rw [List.length_cons,Nat.add_comm,Carrier.add,List.foldl_cons]
    rw [nextCells,front h] at g
    exact ⟨f,g⟩

theorem stage {x : Row} {c : Cell} {cs : List Cell} {q : Bool}
    (h : valid x (c::cs) q) :
    Agree 0 (ray x c.ticks) (shift (tape cs) (-2)) ∧
      scan (ray x c.ticks)=carry (c.next q) := by
  have f := h.1
  rw [tape] at f
  obtain ⟨u,v⟩ := read f
  rw [duration] at u v
  exact ⟨u,v.trans (finish c h.2)⟩

theorem restored {x : Row} {c : Cell} {cs : List Cell} {q : Bool}
    (h : valid x (c::cs) q) : valid (advance x c) cs (c.next q) := by
  obtain ⟨g,v⟩ := stage h
  have f := initialPair cs
  rw [head,Prod.mk.injEq] at f
  rw [scan,carry,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at v
  refine ⟨?_,v.2.2⟩
  intro j l
  by_cases a : j=0
  · subst j
    exact v.2.1.trans f.2.symm
  by_cases b : j= -1
  · subst j
    exact v.1.trans f.1.symm
  rw [advance,shift,g _ (by omega),shift,show (-2:Int)+(2+j)=j by omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
