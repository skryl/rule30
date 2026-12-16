import Rule30.QueueDialBraidEdit
import Rule30.WatchHeadCanalEdge

/-! Permanent diagnostic veto from a single additional discrepancy.
The edited head looks like a half-period jump at all higher sites.
If one site below it distinguishes those histories before the next
tap, the edited suffix cannot ever meet the original one again. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Fast (Clock)
open Ruler (frame)
open Tower.Sentry.Canal (Edge.Finite)

variable (c : Clock) (j : Nat)

theorem propagated (h : c.P=1) {a b : Nat}
    (g : Reach.same c.x (c.tap j) a b) :
    ∀i>c.tap (j+1),frame c.x a i=frame c.x b i := by
  have z (u v : Nat) (l : v≤u) (p : Reach.same c.x (c.tap j) u v) :
      ∀i>c.tap (j+1),frame c.x u i=frame c.x v i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨m,e⟩ := (Reach.exactGap c j (k:=0) h v d).mp p
    rw [e]
    have b : DoubleTape.Returns c.x (c.tap (j+1)+1) (Reach.slot c (j+1)) :=
      fun i g => (c.change _).2 i (by omega)
    intro i hi
    rw [Nat.add_comm]
    exact b.repeatAt m v i (by omega)
  rcases Nat.le_total b a with l|l
  · exact z _ _ l g
  exact fun i p => (z _ _ l (fun r u => (g r u).symm) i p).symm

def defect (a : Nat) (y : Row) :=
  ∃i>c.tap (j+1), y i≠frame c.x (a+Reach.slot c j) i

theorem cannotMeet (h : c.P=1) (a : Nat) {y : Row}
    (e : Rightmost y (frame c.x a) (c.tap j))
    (w : defect c j a y) (g : Edge.Finite c.x) (f : Edge.Finite y) (t v : Nat) :
    ¬∀i>c.tap (j+1),frame y t i=frame c.x v i := by
  have r : Rightmost (frame c.x (a+Reach.slot c j)) (frame c.x a) (c.tap j) := by
    rw [Nat.add_comm];exact Reach.shifted ..
  have u : ∀i≥c.tap j,frame c.x (a+Reach.slot c j) i=y i := by
    intro i l
    by_cases z : i=c.tap j
    · subst i
      rw [Bool.eq_not_of_ne r.1,Bool.eq_not_of_ne e.1]
    rw [r.2 _ (by omega),e.2 _ (by omega)]
  intro m
  have b : Reach.same c.x (c.tap j) (a+Reach.slot c j+t) v := by
    intro i l
    rw [Ruler.add,Ruler.same u t i l,m _ (Int.lt_of_lt_of_le (c.decrease _) l)]
  have eq : ∀i≥c.tap (j+1)+1,frame y t i=frame (frame c.x (a+Reach.slot c j)) t i := by
    intro i l
    rw [←Ruler.add,m _ (by omega),propagated c j h b i (by omega)]
  obtain ⟨i,l,p⟩ := w
  exact p (Tower.Sentry.Canal.Edge.previous f (g.frame _) eq i (by omega))

variable (n : Nat) (x y : Bool) (d : Nat)

theorem clear (t : Nat) (i : Int) (l : 4<i) : frame (row n x y) t i=false := by
  have a : frame (row n x y) (1*t) i=row n x y i :=
    (clock n x y).fixed t i (by change 4≤i;omega)
  rw [Nat.one_mul] at a
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=1+↑k := ⟨(i-1).toNat,by omega⟩
  rw [a,top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases x <;> cases y <;> decide : cap x y<2^4)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def sealed := defect (clock n x y) (index n d+1) (tick n x y d) (edit n x y d)

theorem permanent (l : d≤1) (w : sealed n x y d) (s : Nat) (p : s≤2) (t : Nat) :
    read n s (frame (edit n x y d) t)=false := by
  have z := west n x y d
  have g : Edge.Finite (row n x y) := Tower.Sentry.Canal.Edge.bounded (top _ _ _)
  have f : Edge.Finite (edit n x y d) :=
    ⟨4,fun i h => ((changed _ _ _ _).2 i (by omega)).trans (clear _ _ _ _ _ h)⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have m := selected _ _ _ _ _ _ p h
  apply cannotMeet (clock n x y) (index n d+1) rfl _ (changed _ _ _ _) w g f t (tick n x y s)
  intro i hi
  by_cases b : i≤4
  · apply m _ _ b
    have r : index n d+1+1≤rank n s := by unfold index rank;split <;> omega
    rcases Nat.eq_or_lt_of_le r with o|o
    · rw [o] at hi;omega
    exact Int.le_of_lt (Int.lt_trans ((clock n x y).decreasing o) hi)
  have e := (Ruler.front (changed n x y d) t).2 i (by omega)
  rw [←Ruler.add] at e
  change frame (edit n x y d) t i=frame (row n x y) (tick n x y s) i
  rw [e,clear _ _ _ _ _ (by omega),clear _ _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
