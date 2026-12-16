import Rule30.DoubleTapePentRadixShiftDate

/-! Two independently timed one-zero streams. When the second
stream goes low first, that literal meets the station twice with
different placement. The first alarm comes after a full wrap of
the cyclic program exactly for that order of the operands. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift.Compare
open Tag (Alarm)

variable {d : Nat} (n m : Fin d)

def input (j : Fin d) (i : Nat) := decide (i%d≠j.val)
def plan : Schedule := ⟨fun i => (input n i,input m i)⟩
def date := if n.val=m.val then 2*n.val+2
  else if n.val<m.val then 2*n.val+4 else 2*(m.val+d)+2

theorem repeats : (plan n m).Repeats d := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) n.isLt,fun i => ?_⟩
  simp only [plan,input,Nat.add_mod_right]

theorem prior {i : Nat} (u : i<n.val) (v : i<m.val) : (plan n m).data i=full := by
  simp [plan,input,full,Nat.mod_eq_of_lt (Nat.lt_trans u n.isLt),Nat.ne_of_lt u,Nat.ne_of_lt v]

theorem firstV (h : m.val<n.val) : (plan n m).data m.val=short := by
  simp [plan,input,short,Nat.mod_eq_of_lt m.isLt,Nat.ne_of_lt h]

theorem between (i : Nat) (u : m.val<i) (v : i<m.val+d) : ((plan n m).data i).2=true := by
  change input m i=true
  by_cases l : i<d
  · simp [input,Nat.mod_eq_of_lt l,Nat.ne_of_gt u]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  simp [input,Nat.add_mod_left,Nat.mod_eq_of_lt (show k<d by omega),show k≠m.val by omega]

theorem order : (plan n m).Due (date n m) := by
  unfold date
  split
  next e =>
    apply Schedule.tie _ _ (fun i h => prior n m h (by omega))
    simp [plan,input,Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt m.isLt,e]
  split
  next e =>
    apply Schedule.firstLowU _ _ (fun i h => prior n m h (by omega))
    simp [plan,input,Nat.mod_eq_of_lt n.isLt,Nat.ne_of_lt e]
  next a b =>
    have l := firstV n m (by omega)
    have u := (repeats n m).2 m.val
    rw [l] at u
    have t := (plan n m).secondLowV (m:=m.val) (n:=m.val+d) (by omega)
      (fun r h => prior n m (by omega) h) l (between n m) (by rw [u];rfl)
    rw [u] at t
    exact t

theorem wraps : 2*d<date n m ↔ m.val<n.val := by
  unfold date
  split <;> first | omega | split <;> omega

variable {x : Row}

theorem placement (s : Installed x (plan n m) full) (l : m.val<n.val) :
    let z := orbit x (2*m.val)
    let w := orbit x (2*(m.val+d))
    run z 61269 3815=true ∧ run w 61269 3815=false ∧
    run z 63323 2863=true ∧ run w 63323 2863=true ∧
    run z 65364 1921=false ∧ run w 65364 1921=false ∧
    run z 66389 1460=true ∧ run w 66389 1460=false ∧
    run z 68430 518=false ∧ run w 68430 518=false := by
  have q := fun r (h : r<m.val) => prior n m (Nat.lt_trans h l) h
  have f := firstV n m l
  have a := (s.visit m.val).pins
  have b := (s.visit (m.val+d)).pins
  rw [Schedule.maintained _ _ q,f] at a
  rw [Schedule.shortened _ (by omega) q f (between n m),(repeats n m).2,f] at b
  exact ⟨a.2.1,b.2.1,a.2.2.1,b.2.2.1,a.2.2.2.2.1,b.2.2.2.2.1,
    a.2.2.2.2.2.1,b.2.2.2.2.2.1,a.2.2.2.2.2.2,b.2.2.2.2.2.2⟩

theorem experiment :
    ∃e : Encoding,let x := e.row [true,true]
      Installed x (plan n m) full ∧ Alarm x (anchor (date n m)) ∧
      (simulation (repeats n m)).Rel (CTS.initial _ [true,true]) x ∧
      (2*d<date n m ↔ m.val<n.val) := by
  obtain ⟨e,s⟩ := installation (repeats n m)
  exact ⟨e,s full,(s full).due (order n m),⟨_,full,0,s full,rfl,rfl⟩,wraps n m⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift.Compare
