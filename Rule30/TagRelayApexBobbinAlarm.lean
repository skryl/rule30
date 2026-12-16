import Rule30.TagRelayApexBobbinFlip

/-! Exact recognition at every ordinary tick of the edited comparison
trajectory. The same fixed column rejects all windows that straddle
the single intervention and the next return. -/
namespace Rule30.TagRelay.Apex.Bobbin
open HiddenTile.Holly.Home.Sixteen (Nibble)
set_option maxHeartbeats 2000000

def boundary (n : Nat) := visit*(n+1)
def trial (x : Row) (n t : Nat) : Row :=
  if t<visit*n+17132 then run x t
  else run (edit (run x (visit*n))) (t-(visit*n+17132))

def test (dense : Bool) (v : Nat → Row) (t : Nat) :=
  ∀j,j<Beacon.width false → Beacon.needed false dense j →
    v (t+j) sensor=Beacon.word j

variable {x : Row} {n t : Nat} {i : Nibble} {c : Bool}

theorem single_trial (x : Row) (n : Nat) (j : Int) :
    trial x n (visit*n+17132) j≠sample x n j ↔ j=179 := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,sample,run_add]
  exact single _ _

theorem suffix (x : Row) (n t : Nat) :
    trial x n (boundary n+t)=run (output (run x (visit*n))) t := by
  have a : boundary n=visit*n+17132+420 := by rw [boundary,Nat.mul_succ];rfl
  rw [trial,if_neg (by omega),output,←run_add,a,Nat.add_assoc,Nat.add_sub_cancel_left]

theorem preserved (x : Row) (l : t<boundary n+423) :
    trial x n t sensor=run x t sensor := by
  rw [trial]
  split
  · rfl
  have p : visit*n+17132≤t := by omega
  conv => rhs; rw [←Nat.add_sub_of_le p,run_add,run_add]
  apply light_cone
  intro j _ u
  exact if_neg (show j≠179 by unfold boundary visit at l;unfold visit at *;unfold sensor at u;omega)

theorem prior (g : Prepared x i) (h : position i n=pair c) (dense : Bool)
    (l : t<boundary n) : ¬test dense (trial x n) t := by
  intro a
  by_cases e : t+3286≤boundary n+423
  · have f : Beacon.found false dense x t := by
      intro j d r
      rw [←preserved x (n:=n) (by change j<3286 at d;omega),a j d r]
    obtain ⟨m,rfl,b⟩ := (alarm g dense t).mp f
    have u : m≤n := by unfold boundary visit at l;omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [later,b,stopped] at h
    cases c <;> revert h <;> decide
  have z : boundary n≤t+Beacon.distanceMax false := by
    change boundary n≤t+3263
    omega
  obtain ⟨j,v,s,d⟩ := Beacon.cover false (boundary n-t) (by omega) (by omega)
  have b := Beacon.high _ _ v
  have w := (a _ b.1 (Or.inr (Or.inr v))).trans b.2
  have q : Beacon.Blank (run x (boundary n)) := by
    rw [boundary,←clock]
    exact (Beacon.frame g regular (n+1)).blank
  rw [preserved x (by omega : t+j<boundary n+423),
    show t+j=boundary n+(t+j-boundary n) by omega,run_add,q _ (by omega) (by omega)] at w
  contradiction

theorem endFront (c : Bool) (m : Nat) : position (front c) m=5 ↔ c=true ∧ 3≤m := by
  cases c with
  | false =>
    have b := (cycle _ (by decide : front false∈live) m).2
    have a : position (front false) m≠5 := by
      intro p;rw [p] at b;exact (by decide : (5 : Nibble)∉live) b
    simp [a]
  | true =>
    have e := cutoff (2+m)
    rw [later,show position 3 2=front true by rfl] at e
    rw [e];simp only [true_and];omega

/-- The same bit switches between permanent silence and a first alarm
four visits after the chosen pair. No test time is supplied to the detector. -/
theorem detected (g : Prepared x i) (h : position i n=pair c) (dense : Bool) (t : Nat) :
    test dense (trial x n) t ↔ c=false ∧ ∃k,t=visit*(n+4+k)+2109 := by
  by_cases l : t<boundary n
  · exact iff_of_false (prior g h dense l)
      (by rintro ⟨_,k,rfl⟩;unfold boundary visit at l;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show boundary n≤t by omega)
  have p := ready g n
  rw [h] at p
  have e : test dense (trial x n) (boundary n+u) ↔
      Beacon.found false dense (output (run x (visit*n))) u := by
    simp only [test,Beacon.found,Nat.add_assoc,suffix]
  rw [e,alarm (arrived p).2]
  simp only [endFront,Bool.not_eq_true']
  constructor
  · rintro ⟨m,rfl,a,b⟩
    exact ⟨a,m-3,by unfold boundary visit;omega⟩
  rintro ⟨a,k,hk⟩
  exact ⟨3+k,by unfold boundary visit at *;omega,a,by omega⟩

theorem canceled (g : Prepared x 3) (dense : Bool) (t : Nat) :
    (Beacon.found false dense x t ↔ ∃m,t=visit*m+2109 ∧ 5≤m) ∧
    ¬test dense (trial x 1) t := by
  rw [alarm g dense t,detected g (by rfl : position 3 1=pair true)]
  simp only [cutoff]
  simp

theorem delayed (g : Prepared x 1) (dense : Bool) (m t : Nat) :
    ¬Beacon.found false dense x t ∧
    (test dense (trial x (4*m)) t ↔ ∃k,t=visit*(4*m+4+k)+2109) := by
  have h : position 1 (4*m)=pair false := (cycle _ (by decide : (1 : Nibble)∈live) m).1
  rw [detected g h]
  exact ⟨silent g (by decide) dense t,by simp⟩

end Rule30.TagRelay.Apex.Bobbin
