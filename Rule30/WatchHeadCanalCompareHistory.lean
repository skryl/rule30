import Rule30.WatchHeadCanalCompareBadge

/-! The full physical histories, up to and including a first
report, contain no two copies of the same row at different ages. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

def Clear (x : Row) (d : Nat) := ∀ i<d, ¬Watched.alarm.fires (run x i)

variable {m n r s d : Nat}

theorem positive (p : n<m) :
    Watched.Control.First (board .gt m n) (206+1677*n) := by
  have h := recognized .gt m n
  rw [result,decide_eq_true p,time,show min m n=n by omega] at h
  exact h

private theorem race (p : n<m) (q : s<r)
    (l : Clear (board .gt m n) d)
    (e : run (board .gt m n) d=board .gt r s) :
    206+1677*n=d+(206+1677*s) := by
  have a := positive p
  have b := positive q
  rw [←e] at b
  have u := a.1
  have v := b.1
  rw [←run_add] at v
  have h : d≤206+1677*n := Nat.le_of_not_gt (fun w => l _ w u)
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun w => a.2 _ w v)
  apply Nat.le_of_not_gt
  intro g
  have i := b.2 (206+1677*n-d) (by omega)
  rw [←run_add,Nat.add_sub_of_le h] at i
  exact i u


theorem lightAge (p : n<m) (q : s<r)
    (l : Clear (board .gt m n) d)
    (e : run (board .gt m n) d=board .gt r s) : d=0 := by
  have a := race p q l e
  by_cases z : d=0
  · exact z
  let j := 13*(n-s)-2
  have packet := ((depart p).arrival j).2
  rw [show origin n-41*↑j=origin s+82 by unfold origin j;omega,←run_add] at packet
  have h := transit packet
  rw [←run_add,show 206+129*j+52=d by unfold j;omega,e,clean] at h
  contradiction

theorem fresh (l : Clear (board .gt m n) d)
    (e : run (board .gt m n) d=board .gt r s) : d=0 := by
  have u : n<m ↔ s<r := by
    have v (a b : Nat) : Watched.alarm.eventually (board .gt a b) ↔ b<a := by
      rw [reports,result,decide_eq_true_eq]
    rw [←v,←v,←e]
    constructor
    · rintro ⟨t,p⟩
      have t0 := Nat.le_of_not_gt (fun h => l t h p)
      exact ⟨t-d,by rwa [←run_add,Nat.add_sub_of_le t0]⟩
    rintro ⟨t,p⟩
    exact ⟨d+t,by rwa [run_add]⟩
  by_cases p : n<m
  · exact lightAge p (u.mp p) l e
  exact darkAge (Nat.le_of_not_gt p) (Nat.le_of_not_gt (mt u.mpr p)) e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
