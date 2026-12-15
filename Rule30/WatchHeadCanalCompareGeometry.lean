import Rule30.WatchHeadCanalCompareTest

/-! The two input coordinates are independent. Each input
changes exactly one site of the unbounded periodic medium. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

def firstPort (o : Op) (m : Nat) := origin m+↑(ports o).1
def secondPort (o : Op) (n : Nat) := origin n+↑(ports o).2

def board (o : Op) (m n : Nat) : Row :=
  flip (flip base (firstPort o m)) (secondPort o n)

def which (m n : Nat) : Case :=
  if m<n then .left else if n<m then .right else .both

theorem offsets (o : Op) :
    0<(ports o).1 ∧ (ports o).1<(ports o).2 ∧ (ports o).2≤533 := by
  cases o <;> decide

theorem separate (o : Op) (m n : Nat) : firstPort o m≠secondPort o n := by
  obtain ⟨p,q,r⟩ := offsets o
  unfold firstPort secondPort origin
  omega

theorem literal (o : Op) (m n : Nat) (i : Int) :
    board o m n i=if i=firstPort o m ∨ i=secondPort o n then !base i else base i := by
  have h := separate o m n
  by_cases l : i=firstPort o m
  · subst i
    simp [board,flip,trial,h]
  by_cases r : i=secondPort o n
  · subst i
    simp [board,flip,trial,Ne.symm h]
  simp [board,flip,trial,l,r]


private theorem basic (k : Nat) :
    Agree (lay (origin k) 0 slab) base (origin k+533) := by
  intro i l
  by_cases q : i≤origin k
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=origin k-↑j := ⟨(origin k-i).toNat,by omega⟩
    rw [lower,intact]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=origin k+1+↑j := ⟨(i-origin k-1).toNat,by omega⟩
  rw [upper,base]
  unfold origin at *
  congr 1
  omega

private theorem place {k n d z : Nat} {x : Row} (l : k≤n) (a : 0<d) (b : d≤533)
    (q : Agree (lay (origin k) 0 z) x (origin k+533)) :
    Agree (lay (origin k) 0 (if n=k then z ^^^ 2^(d-1) else z))
      (flip x (origin n+↑d)) (origin k+533) := by
  by_cases e : n=k
  · subst n
    rw [if_pos rfl,show origin k+↑d=origin k+1+↑(d-1) by omega,←complement]
    exact q.edit _
  rw [if_neg e]
  intro i r
  rw [q _ r,flip,trial,if_neg (by unfold origin at *;omega)]


theorem earliest (o : Op) (m n : Nat) :
    Agree (lay (origin (min m n)) 0 (fuel o (which m n)))
      (board o m n) (origin (min m n)+533) := by
  obtain ⟨a,d,c⟩ := offsets o
  have p := place (Nat.min_le_left m n) a (by omega) (basic _)
  have q := place (Nat.min_le_right m n) (by omega) c p
  unfold board firstPort secondPort
  by_cases h : m<n
  · simpa [fuel,which,h,show min m n=m by omega,show n≠m by omega] using q
  by_cases l : n<m
  · simpa [fuel,which,h,l,show min m n=n by omega,show m≠n by omega] using q
  obtain rfl : m=n := by omega
  simpa [fuel,which] using q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
