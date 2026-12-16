import Rule30.CompassGrowthCounterRacePairTagShiftColumnMinimum

/-!
In the continuing regime the three formerly free bits also
settle. After the first three samples at the change the entire
site-8 column is periodic forever, independently of the eastern
field. All three admission modes give this same final word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Center.Reverse (word)
open Scan.Early (admit current)

def steadyBit (u : Nat) := decide (u%11≤1 ∨ u%11=9)
def settles (f : Signal) (T : Nat) :=
  ∀u,3≤u → f (T+u)=steadyBit u

structure Steady (f : Signal) (T : Nat) (w : Way) : Prop extends Switches f T w where
  settled : settles f T

variable {n i j t k u T : Nat} {z : Row} {f : Signal} {w : Way}

private theorem next_zero (a : Cancel.Held z 10) : step z 8=true := by
  have h := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 10).testBit v.val=true →
      localRule (v.val.testBit 1) (v.val.testBit 2) (v.val.testBit 3)=true)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  dsimp only at h
  repeat' rw [Center.word_bit _ _ (by decide)] at h
  exact h

private theorem next_one (a : Cancel.Held z 0) : step z 8=z 8 := by
  have h := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 0).testBit v.val=true →
      localRule (v.val.testBit 1) (v.val.testBit 2) (v.val.testBit 3)=v.val.testBit 2)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  dsimp only at h
  repeat' rw [Center.word_bit _ _ (by decide)] at h
  exact h

private theorem next_two (a : Cancel.Held z 1) (b : z 8=true) : step z 8=false := by
  have h := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 1).testBit v.val=true →
      v.val.testBit 2=true →
      localRule (v.val.testBit 1) (v.val.testBit 2) (v.val.testBit 3)=false)
    ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  dsimp only at h
  repeat' rw [Center.word_bit _ _ (by decide)] at h
  exact h b

theorem final_period (a : ∀u,Cancel.Held (run z u) (u%11)) (l : 3≤u) :
    run z u 8=steadyBit u := by
  have p (v : Nat) (b : 0<v) (e : v%11=0) : run z v 8=true := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [Nat.add_comm,run]
    have h := a r
    rw [show r%11=10 by omega] at h
    exact next_zero h
  have q (v : Nat) (b : 1<v) (e : v%11=1) : run z v 8=true := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤v by omega)
    rw [Nat.add_comm,run]
    have h := a r
    rw [show r%11=0 by omega] at h
    rw [next_one h,p r (by omega) (by omega)]
  by_cases b : u%11≤1
  · rw [steadyBit,decide_eq_true (by omega)]
    rcases show u%11=0 ∨ u%11=1 by omega with e|e
    · exact p u (by omega) e
    exact q u (by omega) e
  by_cases e : u%11=2
  · rw [steadyBit,decide_eq_false (by omega)]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤u by omega)
    rw [Nat.add_comm,run]
    have h := a r
    rw [show r%11=1 by omega] at h
    exact next_two h (q r (by omega) (by omega))
  rw [invariant (a u) (by omega) (by omega),steadyBit]
  simp [b]

theorem stable_mark (h : k≤n) : Steady (line (wet n k)) (change (k+1)) .marker := by
  refine ⟨marker h,?_⟩
  intro u l
  rw [line,column,wet,run_add]
  exact final_period (secure (armed (by unfold amount;omega : k+1<amount n))) l

theorem stable_zero (l : j<2*block n) :
    Steady (column (add n j)) (issue (2*j)) .zero := by
  refine ⟨zero l,?_⟩
  intro u b
  rw [column,add_after _ _ (by omega),Nat.add_sub_cancel_left]
  exact final_period (secure (shut (by omega : 2*j+2≤4*block n)).2) b

theorem stable_one (l : i<4*block n) :
    Steady (column (admitRun n i)) (issue i) .one := by
  refine ⟨one l,?_⟩
  intro u b
  rw [column,admitRun,Guard.splice,if_neg (by unfold issue;omega),
    show issue i+u-(slot i+1)=1+u by unfold issue;omega,run_add]
  apply final_period _ b
  intro v
  rw [←run_add]
  exact Scan.Early.persistent l v

theorem Steady.unique {g : Signal} (a : Steady f T w) (b : Steady g T w) : f=g := by
  funext t
  by_cases l : t<T
  · rw [a.pre t l,b.pre t l]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  by_cases v : u<3
  · rw [a.post u v,b.post u v]
  rw [a.settled u (by omega),b.settled u (by omega)]

theorem same_column {m : Nat} (h : k≤n) (g : k≤m) :
    signal (extra n k)=signal (extra m k) := by
  have a := (stable_mark h).unique (stable_mark g)
  funext t
  rw [signal,signal,warm_wet h,warm_wet g,line,line,column,column,←run_add,←run_add]
  exact congrFun a _

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
