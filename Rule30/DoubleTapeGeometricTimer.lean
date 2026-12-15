import Rule30.DoubleTapeGeometric

/-! The geometric instruction restores its complete input contract
on each positive transition. The lower half-row remains free. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def Timer (x : Row) (n : Nat) (p u v : Bool) :=
  Incoming x 201 (count n) ∧ ∀ j, 184≤j → j<201 → x j=prepared p u v j

def fill (x : Row) (p u v : Bool) : Row :=
  fun j => if j<184 then prepared p u v j else x j

variable {x : Row} {p u v : Bool} {m n : Nat}

theorem Loaded.timer (h : Loaded x n p u v) : Timer x n p u v :=
  ⟨h.1,fun _ _ hi => h.2 _ hi⟩

theorem Timer.load (base : Row) (n : Nat) (p u v : Bool) :
    Timer (fun j => if j<184 then base j else loadCount n p u v j) n p u v := by
  have h := (loadCount.ready n p u v).timer
  refine ⟨h.1.copy (fun _ hj => if_neg (by omega)),?_⟩
  intro j lo hi
  dsimp only
  rw [if_neg (by omega)]
  exact h.2 j lo hi

private theorem Timer.full (h : Timer x n p u v) : Loaded (fill x p u v) n p u v := by
  refine ⟨h.1.copy (fun _ hj => if_neg (by omega)),?_⟩
  intro j hi
  unfold fill
  split
  · rfl
  exact h.2 _ (by omega) hi

private theorem fill.same (x : Row) (p u v : Bool) (t : Nat) (j : Int) (lo : 184≤j) :
    frame (fill x p u v) t j=frame x t j :=
  Ruler.same (fun _ hj => if_neg (by omega)) t j lo

theorem Timer.remaining (h : Timer x n p u v) (le : m≤n) :
    Timer (frame x (129280*m)) (n-m) p u v := by
  constructor
  · obtain ⟨y,a,b⟩ := h.1.step (64*m) (by unfold count;omega)
    rw [show count n-64*m=count (n-m) by unfold count;omega] at b
    refine ⟨y,?_,b⟩
    rw [show shift (frame x (129280*m)) 201=
      shift (run x (2020*(64*m))) (201+2020*↑(64*m:Nat)) by
        funext j
        rw [shift,frame,shift,show 129280*m=2020*(64*m) by omega,
          show j+201+↑(2020*(64*m):Nat)=j+(201+2020*↑(64*m:Nat)) by omega]]
    exact a
  intro j lo hi
  rw [←fill.same x p u v _ _ lo,
    h.full.1.sameLower (prepared.edge p u v) h.full.2 _ (by unfold count;omega) j hi]
  exact prepared.returns p u v m _ lo

theorem Timer.command (h : Timer x n p u v) :
    let hit := frame x 5911 200
    let old := second (frame x 24)
    let new := second (frame x 5922)
    old=rawPair u v ∧ hit=decide (n=0) ∧ new=(old+change p hit)%4 := by
  have c := h.full.command (m:=0) (Nat.zero_le _)
  simp only [Nat.mul_zero,Nat.zero_add,second,fill.same _ _ _ _ _ 184 (by decide),
    fill.same _ _ _ _ _ 185 (by decide),fill.same _ _ _ _ _ 200 (by decide),
    show decide (0=n)=decide (n=0) by exact decide_eq_decide.mpr (by omega)] at c
  exact c

theorem Timer.step (h : Timer x (n+1) p u v) :
    Timer (frame x 129280) n p u v ∧ frame x 5911 200=false ∧
    second (frame x 5922)=second (frame x 24) := by
  obtain ⟨a,b,c⟩ := h.command
  have e : frame x 5911 200=false := b.trans (decide_eq_false (by omega))
  rw [e] at c
  refine ⟨h.remaining (m:=1) (by omega),e,c.trans ?_⟩
  rw [a]
  cases p <;> cases u <;> cases v <;> decide

theorem Timer.zero (h : Timer x 0 p u v) :
    frame x 5911 200=true ∧
    second (frame x 5922)=(second (frame x 24)+if p then 1 else 3)%4 := by
  obtain ⟨_,a,b⟩ := h.command
  have e : frame x 5911 200=true := a.trans (decide_eq_true rfl)
  rw [e] at b
  exact ⟨e,b⟩

theorem Timer.shorten (h : Timer x n p u v) (lt : m<n) :
    let j := rightCell 201 (count m)
    x j=true ∧ Timer (clear x j) m p u v := by
  obtain ⟨a,b⟩ := h.1.shorten (r:=count m) (by unfold count;omega)
  refine ⟨a,b,?_⟩
  intro j lo hi
  rw [clear,if_neg (by unfold rightCell;omega)]
  exact h.2 _ lo hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
