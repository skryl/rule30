import Rule30.ForwardLoomSpoolSource

/-! Independent source timing. At one raw length and one fixed
pair of operands, an interval of first command counts is possible. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live)
open Spark.Source (program Stops stops)

def horizon (n : Nat) (w : Word) := Fold.index n-steps n w

variable {n b c z : Nat} {s w : Word}

theorem Past.bound (p : Past n w) : steps n w+horizon n w=Fold.index n :=
  Nat.add_sub_of_le (by have := p.margin;omega)

theorem first (h : Valid n b z s) (a : Fold.good n b c) :
    Stops (CTS.initial program (input n b c z s)) (index n z) := by
  let w := input n b c z s
  have l : c≤n := h.bound (Or.inl a)
  have p := h.past l
  have f : Stops (CTS.initial program (older n w)) (Fold.index n) := by
    unfold w;rw [h.expand l];exact Fold.first n h.previous a
  have t : steps n w+index n z=Fold.index n := by
    have := p.margin
    rw [steps,h.density l] at this
    unfold w;rw [steps,h.density l,index];omega
  constructor
  · change CTS.halted (state program w (index n z))
    rw [←p.later,t]
    exact f.1
  intro i u
  change ¬CTS.halted (state program w i)
  rw [←p.later]
  exact f.2 _ (by unfold w at t;omega)

theorem permanent (h : Valid n b z s) (a : 3*c<b) (i : Nat) :
    ¬CTS.halted (state program (input n b c z s) i) := by
  have l : c≤n := h.bound (Or.inr a)
  rw [←(h.past l).later,h.expand l]
  exact Fold.permanent n h.previous a _

theorem earlier (h : Valid n b z s) (l : Fold.legal n b c) :
    live program (input n b c z s) (index n z) := by
  rcases l with a|a
  · exact (first h a).2
  exact fun i _ => permanent h a i

theorem classification (h : Valid n b z s) (l : Fold.legal n b c) :
    stops (input n b c z s) ↔ b≤c := by
  rcases l with a|a
  · exact iff_of_true ⟨_,(first h a).1⟩ a.1
  exact iff_of_false (fun ⟨i,f⟩ => permanent h a i f) (by omega)

theorem earlierEnd {r : Nat} (l : z≤n) (u : r<z) : index n z<index n r := by
  have := Spark.Source.popSmall n
  unfold index Fold.index;omega

theorem allTimes (n z : Nat) (a : n<2*z) (l : z≤n) :
    let w := input n 1 1 z (sample n 1 z)
    w.length=size n ∧ weight w=27*n-2*z ∧
    Stops (CTS.initial program w) (index n z) := by
  have h := canonical (by decide : 0<1) (by omega : 1≤n) a l
  have g : Fold.good n 1 1 := ⟨Nat.le_refl _,⟨0,rfl⟩,Nat.one_dvd _⟩
  refine ⟨h.lengthIn (by omega),?_,first h g⟩
  rw [input,count,remain,count,(packed _).2,h.ones,Fold.tail,count,
    Fold.core,Spark.Source.tape,count,Fold.endRun,tokens,tokens,tokens,tokens,
    Fold.boundary,births]
  omega

end Rule30.ForwardLoom.Spool
