import Rule30.DoubleTapeDispatchEdit

/-! Repeated use after a command change. Arbitrary settings of
the two enables lead back into the complete controller after 64
ticks. Its new phase may depend on the command and the old state. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Rule30.Plan.Packed (ones ones_bit)
set_option Elab.async false

def Live (y : Row) (j : Int) (q p : Bool) :=
  Fits y j 291 (lamp q p) ∧ Tail (frame y 1) (j-16) ∧
  Fits (frame y 1) (j-16) 305 (packet q (!p))

def state (q p u v : Bool) := (u ^^ q) && (p || (q && (!v)))

def restart (q p u v : Bool) := mode q ||| (evolve (patched q p u v) 1 <<< 16)

def steps (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => advance (steps z t)

variable {x y : Row} {j : Int} {q p : Bool} {k n z : Nat}

theorem deck.live (h : deck x j k q p) : Live (opening x k) (edge j k) q p := by
  refine ⟨h.present,?_⟩
  rw [opening,←Ruler.add,show 8*k+7+1=8*(k+1) by omega,
    show edge j k-16=edge j (k+1) by unfold edge;omega]
  exact h.next

theorem Live.dual (h : Live y j q p) : Dual y j q p := controls h.1

theorem Live.next (h : Live y j q p) : Live (frame y 8) (j-16) q (!p) := by
  have d : deck (frame y 1) (j-16) 0 q (!p) := by
    rw [deck,edge,Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact h.2
  simpa only [opening,edge,Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
    ←Ruler.add] using d.live

theorem Live.run (h : Live y j q p) (t : Nat) :
    Live (frame y (8*t)) (edge j t) q (cycle p t) := by
  induction t with
  | zero => simpa [Ruler.origin,edge,cycle] using h
  | succ t ih =>
    rw [cycle,Nat.mul_succ,Ruler.add,show edge j (t+1)=edge j t-16 by unfold edge;omega]
    exact ih.next

theorem walk (h : Tail x j) (f : Fits x j n z) (t : Nat) :
    Fits (frame x (8*t)) (edge j t) n (steps z t) := by
  induction t with
  | zero => simpa [Ruler.origin,edge,steps] using f
  | succ t ih =>
    rw [steps,Nat.mul_succ,Ruler.add,show edge j (t+1)=edge j t-16 by unfold edge;omega]
    exact next (h.shift t).1 ih

private theorem low (q p : Bool) : packet q p &&& ones 16=mode q := by
  decide +revert +kernel

theorem Live.changed (h : Live y j q p) (u v : Bool) :
    let y' := frame (set y j u v) 1
    Tail y' (j-16) ∧ Fits y' (j-16) 305 (restart q p u v) := by
  let y' := frame (set y j u v) 1
  have same (i : Int) (hi : i<j) : y' i=frame y 1 i := by
    apply light_cone
    intro r _ _
    exact set.outside _ _ _ _ _ (by omega) (by omega)
  have start : Fits y' (j-16) 16 (mode q) := by
    intro i hi
    rw [same _ (by omega),h.2.2 i (by omega),←low q (!p),Nat.testBit_and,ones_bit,
      decide_eq_true hi,Bool.and_true]
  have rest : Fits y' (j-16+↑(16:Nat)) 289 (evolve (patched q p u v) 1) := by
    rw [show j-16+↑(16:Nat)=j by omega]
    intro i hi
    exact read (set.fits h.1 u v) _ _ (by omega)
  refine ⟨?_,start.join rest (by cases q <;> decide)⟩
  intro n
  apply (h.2.1 n).copy
  · intro i _ _
    exact same _ (by omega)
  have guard := h.2.1.head.2
  rw [show j-16-16+17=j-16+1 by omega] at guard
  exact (same _ (by omega)).trans guard

private theorem table (q p u v : Bool) :
    steps (restart q p u v) 7 &&& ones 305=packet q (state q p u v) := by
  decide +revert +kernel

theorem Live.return (h : Live y j q p) (u v : Bool) :
    Live (frame (set y j u v) 64) (j-128) q (state q p u v) := by
  obtain ⟨a,b⟩ := h.changed u v
  let x := frame (set y j u v) 1
  have d : deck x (j-16) 7 q (state q p u v) := by
    refine ⟨(a.shift _).1,?_⟩
    intro i hi
    rw [←table,Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true]
    exact walk a b 7 i hi
  have atEnd := d.live
  rw [opening,edge,show j-16-16*↑(7:Nat)=j-128 by omega] at atEnd
  unfold x at atEnd
  rw [←Ruler.add] at atEnd
  exact atEnd

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
