import Rule30.WatchHeadCanalLatch

/-! Before activation the western detector is silent. At phase eight
one station suffices to absorb an entire predecessor step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch

variable {x y : Row} {a b : Int} {t : Nat}

/-- The word 010 forces the cell immediately left of it
in the preceding row, regardless of the unknown right part. -/
private theorem force (x : Row) (j : Int)
    (a : Rule30.step x (j+1)=false) (b : Rule30.step x (j+2)=true)
    (c : Rule30.step x (j+3)=false) : x j=true := by
  rw [Rule30.step,show j+1-1=j by omega,show j+1+1=j+2 by omega] at a
  rw [Rule30.step,show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at b
  rw [Rule30.step,show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at c
  exact (show ∀ p q r s t, localRule p q r=false → localRule q r s=true →
    localRule r s t=false → p=true by decide) _ _ _ _ _ a b c

private theorem left (g : ∀ i≤a, Rule30.step x i=Rule30.step y i)
    (h : x a=true) (f : y a=true) (i : Int) (hi : i≤a) : x i=y i := by
  have hit (k : Nat) : x (a-↑k)=y (a-↑k) ∧ x (a-↑k-1)=y (a-↑k-1) := by
    induction k with
    | zero =>
      have e := g a (by omega)
      simp only [Rule30.step,localRule,h,f,Bool.true_or] at e
      simp only [Int.natCast_zero,Int.sub_zero,h,f,true_and]
      exact (show ∀ x y : Bool, (x ^^ true)=(y ^^ true) → x=y by decide) _ _ e
    | succ k ih =>
      rw [show a-↑(k+1:Nat)=a-↑k-1 by omega]
      refine ⟨ih.2,?_⟩
      have e := g (a-↑k-1) (by omega)
      rw [Rule30.step,Rule30.step,ih.2,show a-↑k-1+1=a-↑k by omega,ih.1] at e
      exact (show ∀ x y p q : Bool, localRule x p q=localRule y p q → x=y by decide) _ _ _ _ e
  have v := (hit (a-i).toNat).1
  rwa [show a-↑(a-i).toNat=i by omega] at v

private theorem anchor (h : Lower (Rule30.step x) b 8) : x (b-15)=true := by
  apply force
  · rw [show b-15+1=b-↑(14:Nat) by omega,h]
    decide +kernel
  · rw [show b-15+2=b-↑(13:Nat) by omega,h]
    decide +kernel
  rw [show b-15+3=b-↑(12:Nat) by omega,h]
  decide +kernel

theorem prior (h : Lower (Rule30.step x) b 8) : Lower x (b-41) 8 := by
  have l := lower b 7 0
  have q : Lower (Rule30.step (lay b 7 0)) b 8 := l.next
    (fun f => by have e := f.2;rw [top] at e;contradiction)
  have a (i : Int) (hi : i≤b-15) : Rule30.step x i=Rule30.step (lay b 7 0) i := by
    rw [show i=b-↑(b-i).toNat by omega,h,q]
  intro i
  rw [left a (anchor h) (anchor q) _ (by omega),l.west]

theorem west (h : Lower (run x t) b 8) : Lower x (b-41*↑t) 8 := by
  induction t generalizing b with
  | zero => simpa using h
  | succ t ih =>
    rw [show b-41*↑(t+1:Nat)=b-41-41*↑t by omega]
    exact ih (prior h)

def distance (t n : Nat) := t+5+n
def origin (t n : Nat) := site (distance t n)

theorem initial {n : Nat} (h : Lower (run x t) (origin t n) 8) : Lower x (site n) 0 := by
  have l := (west h).west.west.west.west.west
  rw [show origin t n-41*↑t-41-41-41-41-41=site n by unfold origin site distance;omega] at l
  exact l.phase (by decide)

theorem before {n : Nat} (h : Lower (run x t) (origin t n) 8) (u : Nat) (l : u≤t) :
    ¬Watched.alarm.fires (run x u) := by
  rw [show t=u+(t-u) by omega,run_add] at h
  have q := (west h).far (u+4+n)
  rw [show origin (u+(t-u)) n-41*↑(t-u:Nat)-41*↑(u+4+n+1:Nat)=0 by
      unfold origin site distance;omega] at q
  exact fun e => q ((atZero _).mp e)

theorem first {n : Nat} (h : Input (run x t) (origin t n) true) :
    Watched.Control.First x (t+(55+129*distance t n)) := by
  obtain ⟨p,q⟩ := fires (report h (distance t n)).1
  refine ⟨by rwa [run_add],?_⟩
  intro i l
  by_cases u : i≤t
  · exact before h.1 _ u
  rw [show i=t+(i-t) by omega,run_add]
  exact q _ (by omega)

theorem never {n : Nat} (h : Input (run x t) (origin t n) false) :
    ¬Watched.alarm.eventually x := by
  rintro ⟨i,f⟩
  by_cases u : i≤t
  · exact before h.1 _ u f
  rw [show i=t+(i-t) by omega,run_add] at f
  exact absent (quiet h) ⟨_,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
