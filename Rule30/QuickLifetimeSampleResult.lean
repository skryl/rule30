import Rule30.QuickLifetimeSamplePair

/-!
Two consecutive autonomous NOR gates on three literal inputs.
After the first answer, changing only site 7 still leaves the third
input intact at its sampling tick. There is no cutoff. The same
sampling and feedback law continues on the evolving right word.
-/
namespace Rule30.Quick.Seven.Sampler
open Lifetime (change)

structure Program (z : Row) (p q r : Bool) : Prop where
  left : run z 30 7=p
  second : run z 49 10=q
  first : run z 54 7=nor p q
  saved : run z 84 7=nor p q
  third : run z 103 10=r
  answer : run z 108 7=nor (nor p q) r
  alternate : ∀ b,
    let y := change (run z 54) b
    run y 30 7=b ∧ run y 49 10=r ∧ run y 54 7=nor b r ∧
      (∀ k, Loop (run y (30+54*k)))
  loop : ∀ k, Loop (run z (30+54*k))

private theorem staged {p v : Bool} {u : Row} (h : Ready p u)
    (s : run u 19 10=v) : run u 24 7=nor p v ∧ run u 54 7=nor p v := by
  rw [(computed h).2.2.2,(data (next h)).1,result,sample,s,(data h).1]
  exact ⟨rfl,rfl⟩

theorem performs (p q r : Bool) (a : Nat) : Program (seed p q r a) p q r := by
  let z := seed p q r a
  obtain ⟨h,g,e⟩ := inputs p q r a
  change Ready p (run z 30) at h
  change run z 49 10=q at g
  change ∀ b, run (change (run z 54) b) 49 10=r at e
  have s : run (run z 30) 19 10=q := by rw [←run_add];exact g
  obtain ⟨y,t⟩ := staged h s
  rw [←run_add] at y t
  have done (b : Bool) :
      let u := change (run z 54) b
      run u 30 7=b ∧ run u 49 10=r ∧ run u 54 7=nor b r ∧
        (∀ k, Loop (run u (30+54*k))) := by
    have c := (edited h b).2.1
    rw [←run_add] at c
    have w := e b
    rw [show 49=30+19 by decide,run_add] at w
    have a1 := (staged c w).1
    rw [←run_add] at a1
    refine ⟨(data c).1,e b,a1,?_⟩
    intro k
    rw [run_add]
    exact forever c _
  have f : change (run z 54) (nor p q)=run z 54 := by
    funext j
    rw [change]
    split
    · next l => rw [l];exact y.symm
    rfl
  have w := done (nor p q)
  dsimp only at w
  rw [f,←run_add,←run_add,←run_add] at w
  refine ⟨(data h).1,g,y,t,w.2.1,w.2.2.1,done,?_⟩
  intro k
  rw [run_add]
  exact forever h _

theorem Program.gates {z : Row} {p q r : Bool} (a : Program z p q r) (k : Nat) :
    run z (30+54*(k+1)) 7=
      nor (run z (30+54*k) 7) (run z (30+54*k+19) 10) := by
  rw [show 30+54*(k+1)=30+54*k+54 by omega,run_add z _ 54,run_add z _ 19]
  exact (a.loop k).feedback

theorem Program.pulses {z : Row} {p q r : Bool} (a : Program z p q r) (k t : Nat) (l : t<54) :
    Life.late.fires (run z (30+54*k+t)) ↔
      ((t=22 ∨ t=52) ∧ run z (30+54*(k+1)) 7=true) ∨
      (t=37 ∧ run z (30+54*(k+1)) 7=false) := by
  rw [show 30+54*(k+1)=30+54*k+54 by omega,run_add z _ 54,run_add z _ t]
  exact (a.loop k).branch t l

end Rule30.Quick.Seven.Sampler
