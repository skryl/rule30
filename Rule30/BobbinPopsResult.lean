import Rule30.BobbinPopsDisplay

/-! Finite high-command rigidity and the sampled reader bound for the same ordinary row. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

variable {w : Word} {t u : Nat} {s : State} {f : Stream} {i j h k m n : Nat}

theorem criterion (s : State) (l : s.ones≠[]) (a : 0<n) :
    Repeats s n (s.ones.length+3*n) ↔ steps s n=s :=
  repeats_iff l a

theorem allCommands (a : 0<n)
    (g : Repeats (read w t) n ((read w t).ones.length+3*n)) :
    let D := span (sample (read w t) n) n
    n≤D ∧ D≤5*n ∧ BinaryCycle w (frontier w t) D ∧
      ∀ j,(line source w (frontier w t+j)).length≤5*((read w t).ones.length+n) :=
  ⟨(span.bounds _ _).1,(span.bounds _ _).2,(g.stream a).binary (sample.period _ _) a,
    g.bound a⟩

theorem tails (g : Growing w) (a : i<j) :
    ∃ k,j+k<(read w t).ones.length+3*j ∧
      head (read w t) (i+k)≠head (read w t) (j+k) := g.separate _ a

theorem fixedSites {M B : Nat} (R : Reader Word M) (b : R.Limit B)
    (d : Matches (R.output observed) (read (Loop.input 0 false) 0) h) :
    h<2+9*M*B := by
  have e := ordinaryGrowth.readerBound R observed.periodic (by decide) b d
  rw [show (read (Loop.input 0 false) 0).ones.length=2 from rfl] at e
  rwa [show 9*M*B=3*(M*3*B) by rw [Nat.mul_comm M 3,←Nat.mul_assoc,←Nat.mul_assoc]]

theorem onePerClock {M : Nat} (R : Reader Unit M) (b : R.Limit 1)
    (d : Matches (R.output (fun _ => ())) (read w t) h) (g : Growing w) :
    h<(read w t).ones.length+3*M := by
  simpa using g.readerBound R (x:=fun _ => ()) (P:=1) (fun _ => rfl) (by decide) b d

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
