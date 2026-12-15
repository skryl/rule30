import Rule30.HiddenTileCurtainTrace

/-!
A branch whose first differing ray lies at terminal site j.
If the already chosen suffix never reports, at most one branch
can report while the next 78 rays cross the alarm.
-/
namespace Rule30.HiddenTile.Curtain
open Ruler (frame)
open Restart (edge gap)

def site (m t : Nat) : Int := -170+↑(gap m)-↑t
def Warn (x : Row) (m : Nat) (k : Int) := ∃ t, t<gap m ∧ -5≤edge m+↑t ∧
  k≤site m t ∧ detector.fires (run x t)

def test (x : Row) (m : Nat) (k : Int) :=
  (List.range (gap m)).any fun t =>
    decide (-5≤edge m+↑t ∧ k≤site m t) &&
    (List.range 171).all fun i => run x t (-170+↑i)==mark.testBit i

variable {x y : Row} {m t u : Nat} {j k l : Int}

theorem tested : test x m k=true ↔ Warn x m k := by
  simp only [test,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,beq_iff_eq,Warn]
  apply exists_congr
  intro t
  rw [fires]
  have h : (∀ a : Nat, a<171 → run x t (-170+↑a)=mark.testBit a) ↔
      Strip (frame x t) (-170-↑t) 171 mark := by
    unfold Strip frame
    simp only [show ∀ a : Nat, (-170:Int)-↑t+↑a+↑t= -170+↑a from fun _ => by omega]
  rw [h,and_assoc]

theorem transfer (a : Track x m) (b : Track y m)
    (last : ∀ i, k≤i → i<top m → run x (gap m) i=run y (gap m) i)
    (bad : Warn x m k) : Warn y m k := by
  obtain ⟨t,l,r,h,f⟩ := bad
  refine ⟨t,l,r,h,?_⟩
  rw [fires] at f ⊢
  intro i hi
  rw [←a.equal b last (by omega) _ (by unfold site at h;omega) (by omega)]
  exact f _ hi

theorem conflict (a : Track x m) (b : Track y m)
    (last : ∀ i, j<i → i<top m → run x (gap m) i=run y (gap m) i)
    (ht : t<u) (hu : u<gap m) (p : -5≤edge m+↑u)
    (s : site m t≤j) (z : j-77≤site m u)
    (f : detector.fires (run x t)) (g : detector.fires (run y u)) : False := by
  unfold site at *
  apply noRepeat (d:=u-t) (by omega) (by omega) f (y:=y)
  · rwa [Nat.add_sub_of_le (by omega : t≤u)]
  intro i lo hi
  have q := a.equal (j:=j+1) b (fun i h => last i (by omega)) (t:=u)
    (by omega) (i-↑u) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega : t≤u),←Int.sub_add_cancel i (↑u)] <;> exact q

theorem choose (a : Track x m) (b : Track y m) (hj : j<top m)
    (last : ∀ i, j<i → i<top m → run x (gap m) i=run y (gap m) i)
    (diff : run x (gap m) j≠run y (gap m) j)
    (e : ¬Warn x m (j+1)) (r : ¬Warn y m (j+1))
    (s : j-77≤k) (v : j-77≤l) (bad : Warn x m k) : ¬Warn y m l := by
  obtain ⟨t,ht,p,z,f⟩ := bad
  rintro ⟨u,hu,q,w,g⟩
  have t1 : site m t≤j := by
    apply Int.le_of_not_gt;intro h
    exact e ⟨t,ht,p,by omega,f⟩
  have u1 : site m u≤j := by
    apply Int.le_of_not_gt;intro h
    exact r ⟨u,hu,q,by omega,g⟩
  rcases Nat.lt_trichotomy t u with h|h|h
  · exact conflict a b last h hu q t1 (by omega) f g
  · subst u
    rw [fires] at f g
    unfold site at *
    have same := (f (j-↑(gap m)+170+↑t).toNat (by omega)).trans
      (g _ (by omega)).symm
    rw [show (-170:Int)-↑t+↑(j-↑(gap m)+170+↑t).toNat=j-↑(gap m) by omega] at same
    exact a.different b hj last diff (by omega) same
  exact conflict b a (fun i h l => (last i h l).symm) h ht p u1 (by omega) g f

end Rule30.HiddenTile.Curtain
