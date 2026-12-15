import Rule30.QuickStopFreeMapWindow

/-! The four-bit test is sampled every eleven ticks from
the first return. The independent site-3 alarm still reads
every ordinary tick. -/
namespace Rule30.Quick.Stop.Free.Port.Map
open Port.Queue (Stable)

def four (x : Row) := (low x / 2^21)%16
def scan (x : Row) (k : Nat) := decide (0<k) && hit4 (four (run x (11*k)))

variable {x : Row} {k : Nat}

theorem four_bit (x : Row) {i : Nat} (h : i<4) : (four x).testBit i=x (22+↑i) := by
  rw [four,show 16=2^4 by decide,←Agree.truncate _ _ _ h,←Nat.testBit_add,
    low_bit _ (by omega),show (1:Int)+↑(i+21:Nat)=22+↑i by omega]

theorem returned (a : Primed x) (b : delay x=0) :
    digit (run x 11)≠682 ∧ delay (run x 11)=(if hit4 (four (run x 11)) then 2 else 0) := by
  have p := readProfile a
  rw [now p] at b
  let i := digit x%512
  have m : i<512 := Nat.mod_lt _ (by decide)
  have u : Upper x 29 (key i) := by
    apply trim p.2 (by decide)
    unfold i key;omega
  obtain ⟨l,w,y⟩ := beginWindow ⟨i,m⟩ (by dsimp [i];rw [Nat.mod_mod_of_dvd _ (by decide)];exact b)
  have v : (window 0).has x := by
    refine ⟨⟨_,l⟩,?_⟩
    dsimp only
    rw [w,y];exact u
  obtain ⟨r,z⟩ := follow windowSteps v (Nat.le_refl _) (fun j g => by
    rw [a.clock g,Nat.mod_eq_of_lt g])
  obtain ⟨s,t,d⟩ := visible r
  rw [s] at z
  have c := z.equal (d:=29) (by decide) (by decide)
  constructor
  · unfold digit
    omega
  rw [tap z (by decide),d,four,show (low (run x 11)/2^21)%16=
    ((window 11).get r.val/2^21)%16 by omega]

theorem later (a : Primed x) (g : ∀ j<k,issued x j=false) (l : 0<k) :
    read x k≠682 ∧ choice x k=(if scan x k then 2 else 0) := by
  obtain ⟨d,rfl⟩ : ∃ d,k=d+1 := ⟨k-1,by omega⟩
  have b : delay (run x (11*d))=0 := by
    have v := g d (by omega)
    simp [issued,choice] at v;exact v
  rw [read,choice,scan,decide_eq_true l,Bool.true_and,Nat.mul_succ,run_add]
  exact returned (a.visit (k:=d) (fun j h => g _ (by omega))) b

private theorem same (a : Primed x) (b : delay x=0) (g : ∀ j<k,issued x j=false) :
    choice x k=(if scan x k then 2 else 0) := by
  cases k
  · exact b
  exact (later a g (by omega)).2

theorem first (a : Primed x) (b : delay x=0) :
    First (issued x) k ↔ First (scan x) k := by
  have e (j : Nat) (g : ∀ l<j,issued x l=false) : issued x j=scan x j := by
    rw [issued,same a b g]
    cases scan x j <;> decide
  constructor
  · intro g
    exact ⟨(e k g.2).symm.trans g.1,fun j l =>
      (e j (fun i h => g.2 i (by omega))).symm.trans (g.2 j l)⟩
  intro h
  have u : ∀ j<k,issued x j=false := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro l
      rw [e j (fun i v => ih i v (by omega)),h.2 j l]
  exact ⟨(e k u).trans h.1,u⟩

theorem detector (a : Primed x) (b : delay x=0) (t : Nat) :
    reports x t ↔ ∃ j,First (scan x) j ∧ t=11*j+32 := by
  rw [a.exact.2.2.2]
  apply exists_congr
  intro j
  rw [first a b]
  apply and_congr_right
  intro h
  rw [arrival,same a b ((first a b).mpr h).2,h.1,if_pos rfl]
  omega

theorem unresolved (a : Primed x) (n : digit x≠682) :
    Stable x ↔ ∀ j,switch (read x j)=true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro q
    have v : ∃ j,settled x j=true := by
      apply Classical.byContradiction
      intro e
      apply q
      intro j
      have u := Bool.eq_false_iff.mpr (show settled x j≠true from fun f => e ⟨j,f⟩)
      simpa [settled] using u
    obtain ⟨j,g⟩ := earliest v
    apply (forecast a g _).unstable h
    cases j
    · exact n
    exact (later a (before a g.2) (by omega)).1
  intro g
  exact wait a (fun j => by simp [settled,g])

end Rule30.Quick.Stop.Free.Port.Map
