import Rule30.DoubleTapePentWatch

/-!
Two expanded five-state signals cannot be 101, 202 or 303 ticks
apart. For the first offset use a fixed prefix, for the other two
read the travelling marker four or five ticks after a lane return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Ruler Routing.Op Watch Receiver.Wave.Dispatch
set_option Elab.async false

structure Strong (x : Row) (q : State) : Prop extends Burst x q where
  seam : Fits x (-61) 7 110
  packet : Fits x (-54) (length q) (expanded q)

private def stockPrefix := 52581863705862909689042809183764
private def start (q : State) := (stockPrefix ||| (110 <<< 109)) ||| (expanded q <<< 116)
private def index (q : State) := if q=0 then 5 else if q=1 then 6 else 12

variable {x y : Row} {q r : State} {j : Int} {t : Nat}

private theorem ready (h : Strong x q) : Fits x (-170) (116+length q) (start q) := by
  have e : Fits x (-170) 109 stockPrefix := by
    intro i hi
    rw [h.west _ (by omega)]
    exact (show ∀ k : Fin 109,stock 0 (-170+k.val)=stockPrefix.testBit k.val by
      decide +kernel) ⟨i,hi⟩
  exact (e.join h.seam (by decide)).join h.packet (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked (q : State) :
    index q<Quick.clear (start q) (116+length q) 101 ∧
    (evolve (start q) 101).testBit (index q)=true := by decide +revert +kernel

private theorem first (a : Strong x q) (b : Burst y r)
    (same : ∀ j≥(-820:Int),run x 101 j=y j) : False := by
  have h := (Quick.reveal (ready a) 101) (index q) (checked q).1
  rw [(checked q).2,frame,same _ (by omega)] at h
  have no : y (-64)=false ∧ y (-63)=false ∧ y (-57)=false :=
    ⟨b.west _ (by decide),b.west _ (by decide),b.flag⟩
  rcases cases5 q with rfl|rfl|rfl|rfl|rfl
  · exact absurd h (by rw [show (-170:Int)+↑(index 0)+↑(101:Nat)= -64 by decide,no.1];decide)
  · exact absurd h (by rw [show (-170:Int)+↑(index 1)+↑(101:Nat)= -63 by decide,no.2.1];decide)
  all_goals exact Bool.false_ne_true (no.2.2.symm.trans h)

theorem contact (h : Lane .right x t j) :
    frame x 4 (j-1)=true ∧ frame x 5 (j-6)=true := by
  have a : (95+j+11*t)%101=90 := h.1
  have z : Fits x (j-6) 11 1130 := by
    intro i hi
    by_cases b : i<6
    · rw [h.early _ (by omega),stock,bit.same (j:=84+i) (by omega)]
      exact (show ∀ k : Fin 6,bit (84+k.val)=(1130:Nat).testBit k.val by
        decide +kernel) ⟨i,b⟩
    rw [show j-6+↑i=j+↑(i-6:Nat) by omega,h.2.1.1 _ (by change _<5;omega)]
    exact (show ∀ k : Fin 11,6≤k.val →
      (17:Nat).testBit (k.val-6)=(1130:Nat).testBit k.val by decide +kernel)
      ⟨i,hi⟩ (by dsimp;omega)
  have v : Fits x (j-1) 6 35 := by
    intro i hi
    rw [show j-1+↑i=j-6+↑(5+i:Nat) by omega,z _ (by omega)]
    exact (show ∀ k : Fin 6,(1130:Nat).testBit (5+k.val)=(35:Nat).testBit k.val by
      decide +kernel) ⟨i,hi⟩
  have b := Quick.reveal v 4 0 (by decide)
  have c := Quick.reveal z 5 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at b c
  exact ⟨b,c⟩

private theorem second (a : Burst x 0) : run x 202 (-63)=true := by
  have h := (contact (a.lane.right 4).1).1
  rw [←Ruler.add,←Ruler.add,frame] at h
  exact h

set_option maxRecDepth 4096 in
private theorem crest (a : Burst x q)
    (e : (q=0 ∧ t=303) ∨ (q=1 ∧ t=202)) : run x t (-57)=true := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := (contact (a.lane.right 14).1).2
    rw [←Ruler.add,←Ruler.add,frame] at h
    exact h
  have h := (contact (a.lane.right 9).1).2
  rw [←Ruler.add,←Ruler.add,frame] at h
  exact h

theorem Strong.gap (a : Strong x q) (b : Burst y r)
    (same : ∀ j≥(-820:Int),run x t j=y j) : t=0 := by
  rcases a.toBurst.gap b same with e|e|e
  · exact e
  · subst t;exact False.elim (first a b same)
  exfalso
  by_cases z : q=0 ∧ t=202
  · rcases z with ⟨rfl,rfl⟩
    have h := second a.toBurst
    rw [same _ (by decide),b.west _ (by decide)] at h
    exact absurd h (by decide)
  have v : run x t (-57)=true := by
    by_cases u : (q=0 ∧ t=303) ∨ (q=1 ∧ t=202)
    · exact crest a.toBurst u
    rcases cases5 q with rfl|rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl
    all_goals first | exact False.elim (z ⟨rfl,rfl⟩)
                    | exact False.elim (u (Or.inl ⟨rfl,rfl⟩))
                    | exact False.elim (u (Or.inr ⟨rfl,rfl⟩))
                    | rw [clipped a.toBurst (by decide) (by decide)];decide
  rw [same _ (by decide),b.flag] at v
  contradiction

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
