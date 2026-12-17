import Rule30.BobbinStationCycle

/-!
One diagnostic replacement at a specified crossing, followed only
by ordinary Rule 30. Every later crossing sees the changed contents.
The timed stationary decision is included for any earlier crossing.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Flight (span site Blank)
open Fresh (assign)
set_option Elab.async false
set_option maxHeartbeats 1400000

def loadTime (m k : Nat) := span m k+1088
def original (m n k : Nat) := run (startRow m n true true) (loadTime m k)
def replace (m n k : Nat) (p q : Bool) :=
  assign (assign (original m n k) (site m n k 1081) p) (site m n k 537) q

def resume (m n k : Nat) (p q : Bool) (r t : Nat) : Row := fun i =>
  run (replace m n k p q) (span m r+t) (site m n (k+r) i)

variable (m n k : Nat) (p q : Bool)

theorem isolated :
    replace m n k p q (site m n k 1081)=p ∧ replace m n k p q (site m n k 537)=q ∧
    ∀ i, i≠site m n k 1081 → i≠site m n k 537 →
      replace m n k p q i=original m n k i := by
  have u : site m n k 1081≠site m n k 537 := by unfold site;omega
  refine ⟨?_,?_,?_⟩
  · rw [replace,assign,if_neg u,assign,if_pos rfl]
  · rw [replace,assign,if_pos rfl]
  intro i a b
  rw [replace,assign,if_neg b,assign,if_neg a]

theorem unedited (bound : 6352≤m) :
    replace m n k true true=original m n k := by
  obtain ⟨_,_,a,b,_⟩ := recurring m n true true bound k
  have u : original m n k (site m n k 1081)=true := a
  have v : original m n k (site m n k 537)=true := b
  obtain ⟨c,d,e⟩ := isolated m n k true true
  funext i
  by_cases hi : i=site m n k 1081
  · rw [hi,c,u]
  by_cases lo : i=site m n k 537
  · rw [lo,d,v]
  exact e i hi lo

theorem frontier :
    Blank (replace m n k p q) (site m n k 1150) := by
  intro i hi
  rw [(isolated m n k p q).2.2 _ (by unfold site at *;omega)
    (by unfold site at *;omega)]
  exact (backgrounds m n true true).2.later (loadTime m k) _
    (by unfold loadTime;unfold site at hi;omega)

private theorem same (bound : 6352≤m) :
    Local (replace m n k p q) (edit (run (row true true) 1088) p q)
      (-5201) (site m n k 0) := by
  have e (i : Int) : site m n k i=i+site m n k 0 := by unfold site;omega
  have a : Local (original m n k) (run (row true true) 1088) (-5201)
      (site m n k 0) := by
    intro i hi
    rw [←e i]
    exact replay _ _ _ _ bound _ _ _ (by omega)
  rw [replace,e 1081,e 537]
  exact (a.write 1081 p).write 537 q

theorem transport (bound : 6352≤m) (r t : Nat) (i : Int) (lo : -5201+↑t≤i) :
    resume m n k p q r t i=run (edit (run (row true true) 1088) p q) t i := by
  rw [resume,stride,Flight.copies (frontier m n k p q) _ _ _ _
    (by unfold site;omega)]
  rw [show site m n k i=i+site m n k 0 by unfold site;omega]
  exact (same m n k p q bound).next t i lo

/-- Any number of additional passages preserves the diagnostic setting.
The answer is a joint function of the two records. -/
theorem returns (bound : 6352≤m) (r : Nat) :
    let f := resume m n k p q r
    f 0 1081=p ∧ f 0 537=q ∧ f 4904 1=Pair.nand p q ∧ f 5168 6=(p && q) ∧
    (Pair.detector.fires (f 5168) ↔ (p && q)=true) := by
  have h := transport m n k p q bound r
  obtain ⟨a,b,c⟩ := modified p q
  have u : edit (run (row true true) 1088) p q 1081=p := by simp [edit,assign]
  have v : edit (run (row true true) 1088) p q 537=q := by simp [edit,assign]
  refine ⟨(h 0 _ (by decide)).trans u,(h 0 _ (by decide)).trans v,
    (h _ _ (by decide)).trans a,(h _ _ (by decide)).trans b,?_⟩
  exact (sameAlarm (fun i lo _ => h 5168 i (by omega))).trans c

theorem stationary (bound : 6352≤m) (le : k≤n) :
    let t := span m n+6256-loadTime m k
    Pair.detector.fires (run (replace m n k p q) t) ↔ (p && q)=true := by
  have h := (returns m n k p q bound (n-k)).2.2.2.2
  have eq : span m k+span m (n-k)=span m n := by
    rw [span,span,span,←Nat.add_mul,Nat.add_sub_of_le le]
  have e : resume m n k p q (n-k) 5168=
      run (replace m n k p q) (span m n+6256-loadTime m k) := by
    funext i
    rw [resume,Nat.add_sub_of_le le,site,show i-↑(span m n)+↑(span m n)=i by omega,
      show span m (n-k)+5168=span m n+6256-loadTime m k by unfold loadTime;omega]
  rw [e] at h
  exact h

end Rule30.Quad.Command.BobbinStation.Home
