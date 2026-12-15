import Rule30.DoubleScheduleBounds

/-!
Isolate each zero test for one command, with independently prescribed
signed dates. Choose a phase for the separation modulo 32. Delaying C
by full periods and shifting the time origin then place both pulses.
-/
namespace Rule30.Double.State

/-- At separation k, take the listed (A,C) pair and put B at zero.
The table is checked against both neighboring commands below. -/
private def template (k : Fin 32) : State :=
  let table : List (Fin 16 × Int) :=
    [(2,0),(2,1),(2,2),(1,1),(4,3),(3,1),(2,4),(1,3),
     (1,4),(3,3),(3,4),(2,6),(5,6),(4,7),(2,8),(1,7),
     (1,8),(1,9),(3,8),(3,9),(2,10),(1,11),(4,11),(3,11),
     (2,12),(2,13),(1,13),(4,14),(3,13),(1,15),(5,15),(3,15)]
  let p := table[k.val]'k.isLt
  ⟨p.1,0,p.2⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem checked : ∀ k : Fin 32,
    let s := template k
    let r := iterateSource next s k.val
    s.prev.b≠0 ∧ s.b=0 ∧ s.next.b≠0 ∧
    r.prev.c≠0 ∧ r.c=0 ∧ r.next.c≠0 := by
  decide +kernel

private theorem isolated (k : Fin 32) (t : Int) :
    (((template k).atTime t).b=0 ↔ t=0) ∧
    (((template k).atTime t).c=0 ↔ t=k.val) := by
  let s := template k
  have b : (s.atTime (0-1)).b≠0 ∧ (s.atTime 0).b=0 ∧ (s.atTime (0+1)).b≠0 := by
    rw [atTime_pred,atTime_succ,atTime_zero]
    exact ⟨(checked k).1,(checked k).2.1,(checked k).2.2.1⟩
  have c : (s.atTime (k.val-1 : Int)).c≠0 ∧ (s.atTime k.val).c=0 ∧
      (s.atTime (k.val+1 : Int)).c≠0 := by
    rw [atTime_pred,atTime_succ,atTime_nat]
    exact (checked k).2.2.2
  simp only [ne_eq,s.b_interval.2] at b
  simp only [ne_eq,s.c_interval.2] at c
  change ((s.atTime t).b=0 ↔ t=0) ∧ ((s.atTime t).c=0 ↔ t=k.val)
  rw [s.b_interval.2,s.c_interval.2]
  omega

private def residue (t : Int) : Fin 32 := ⟨(t%32).toNat,by omega⟩

def timed (i j : Int) : State :=
  ((template (residue (j-i))).delay 0 ((j-i)/32)).atTime (-i)

theorem timed_zeros (i j t : Int) :
    (((timed i j).atTime t).b=0 ↔ t=i) ∧
    (((timed i j).atTime t).c=0 ↔ t=j) := by
  rw [timed,atTime_add,delay_b,delay_c,(isolated ..).1,(isolated ..).2]
  unfold residue
  dsimp only
  omega

theorem timed_tag (i j t : Int) :
    ((timed i j).atTime t).tag =
      (if t=i then 1 else 0) + (if t=j then 2 else 0) := by
  simp only [tag,(timed_zeros i j t).1,(timed_zeros i j t).2]

theorem timed_active (i j t : Int) :
    ((timed i j).atTime t).tag≠0 ↔ t=i ∨ t=j := by
  rw [timed_tag]
  split <;> split <;> omega

theorem timed_bounds (i j : Int) :
    (timed i j).first=min i j ∧ (timed i j).last=max i j := by
  have f := (timed_active i j _).mp (timed i j).first_active
  have l := (timed_active i j _).mp (timed i j).last_active
  have a := bounds ((timed_active i j i).mpr (Or.inl rfl))
  have b := bounds ((timed_active i j j).mpr (Or.inr rfl))
  omega

end Rule30.Double.State
