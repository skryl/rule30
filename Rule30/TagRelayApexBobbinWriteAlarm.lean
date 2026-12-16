import Rule30.TagRelayApexBobbinWrite

/-! The two local changes have a parity law at the fixed unclocked
station. Including the untouched case, all eight trajectories share
one command and one detector. -/
namespace Rule30.TagRelay.Apex.Bobbin.Write
open HiddenTile.Holly.Home.Sixteen (Nibble)
set_option maxHeartbeats 2000000

def trace (x : Row) (c a b : Bool) (t : Nat) :=
  if t<17132 then run x t
  else if t<visit+17132 then run (first x c a) (t-17132)
  else run (second (emit x c a) b) (t-(visit+17132))

theorem handoff (x : Row) (c a b : Bool) (t : Nat) :
    trace x c a b (visit+t)=
      if b then trial (emit x c a) 0 t else run (emit x c a) t := by
  rw [trace,if_neg (by unfold visit;omega)]
  by_cases h : t<17132
  · rw [if_pos (by omega),show visit+t-17132=420+t by unfold visit;omega,
      run_add,←emit]
    cases b
    · rfl
    rw [if_pos rfl,trial,if_pos (by omega)]
  rw [if_neg (by omega),Nat.add_sub_add_left]
  cases b
  · rw [if_neg (by decide),second,if_neg (by decide),←run_add,
        Nat.add_sub_of_le (by omega)]
  rw [if_pos rfl,second,if_pos rfl,trial,if_neg (by omega)]
  simp only [Nat.mul_zero,Nat.zero_add,run]

theorem ordinary (x : Row) (c : Bool) (t : Nat) :
    trace x c false false t=run x t := by
  have u : first x c false=run x 17132 := by rw [first,if_neg (by decide)]
  by_cases h : t<visit
  · have d : t<visit+17132 := by omega
    rw [trace]
    simp only [if_pos d,u]
    split
    · rfl
    rw [←run_add,Nat.add_sub_of_le (by omega)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show visit≤t by omega)
  rw [handoff,if_neg (by decide),emit,u,←run_add,←run_add]
  rw [←Nat.add_assoc];rfl

variable {x : Row} {c a b : Bool} {t : Nat}

theorem preserved (l : t<visit+423) :
    trace x c a b t sensor=run x t sensor := by
  rw [trace]
  split
  · rfl
  rw [if_pos (by omega)]
  have p : 17132≤t := by omega
  conv => rhs; rw [←Nat.add_sub_of_le p,run_add]
  apply light_cone
  intro j _ u
  cases a with
  | false => rw [first,if_neg (by decide)]
  | true =>
    rw [first,if_pos rfl,Recurrent.toggle]
    exact if_neg (show j≠site c by unfold visit at l;unfold sensor at u;unfold site;omega)

theorem quiet (g : Prepared x (sender c)) (a b dense : Bool) (l : t<visit) :
    ¬test dense (trace x c a b) t := by
  intro e
  by_cases d : t+3286≤visit+423
  · have f : Beacon.found false dense x t := by
      intro j h u
      rw [←preserved (x:=x) (c:=c) (a:=a) (b:=b) (by change j<3286 at h;omega),e j h u]
    obtain ⟨m,rfl,p⟩ := (alarm g dense t).mp f
    rw [show m=0 by unfold visit at l;omega] at p
    cases c <;> revert p <;> decide +kernel
  have z : visit≤t+Beacon.distanceMax false := by
    change visit≤t+3263
    omega
  obtain ⟨j,v,s,u⟩ := Beacon.cover false (visit-t) (by omega) (by omega)
  have h := Beacon.high _ _ v
  have w := (e _ h.1 (Or.inr (Or.inr v))).trans h.2
  have q : Beacon.Blank (run x visit) := by
    have p := (Beacon.frame g regular 1).blank
    rwa [clock,Nat.mul_one] at p
  rw [preserved (by omega : t+j<visit+423),show t+j=visit+(t+j-visit) by omega,
    run_add,q _ (by omega) (by omega)] at w
  contradiction

theorem finishPair (g : Prepared x (pair c)) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ c=true ∧ ∃k,t=visit*(4+k)+2109 := by
  cases c with
  | false => simp [silent g (by decide) dense t]
  | true =>
    rw [alarm g]
    constructor
    · rintro ⟨m,rfl,h⟩
      have a := cutoff (1+m)
      rw [later,show position 3 1=pair true by rfl] at a
      exact ⟨rfl,m-4,by have := a.mp h;unfold visit;omega⟩
    rintro ⟨_,k,rfl⟩
    have a := (cutoff (1+(4+k))).mpr (by omega)
    rw [later,show position 3 1=pair true by rfl] at a
    exact ⟨_,rfl,a⟩

private theorem shift (v w : Nat → Row) (u : Nat)
    (e : ∀k,v (visit+k)=w k) (dense : Bool) :
    test dense v (visit+u) ↔ test dense w u := by
  simp only [test,Nat.add_assoc,e]

private theorem option (v w : Nat→Row) (b : Bool) :
    (fun t => if b then v t else w t) = if b then v else w := by
  cases b <;> rfl

private theorem follow (g : Prepared x (pair c)) (b dense : Bool) (t : Nat) :
    test dense (fun u => if b then trial x 0 u else run x u) t ↔
      pick c b=true ∧ ∃k,t=visit*(4+k)+2109 := by
  rw [option]
  cases b with
  | false =>
    rw [if_neg (by decide)]
    exact finishPair g dense t
  | true =>
    rw [if_pos rfl,detected g (by rfl : position (pair c) 0=pair c)]
    exact and_congr (by cases c <;> decide) Iff.rfl

theorem parity (g : Prepared x (sender c)) (a b dense : Bool) (t : Nat) :
    test dense (trace x c a b) t ↔
      pick (pick c a) b=true ∧ ∃k,t=visit*(5+k)+2109 := by
  by_cases h : t<visit
  · exact iff_of_false (quiet g a b dense h)
      (by rintro ⟨_,k,rfl⟩;unfold visit at h;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show visit≤t by omega)
  have p := sent g a
  have l : (∃k,visit+u=visit*(5+k)+2109) ↔ ∃k,u=visit*(4+k)+2109 := by
    exact exists_congr fun k => by unfold visit;omega
  rw [l]
  exact (shift _ _ u (handoff x c a b) dense).trans (follow p b dense u)

theorem restored (g : Prepared x 3) (a b dense : Bool) (t : Nat) :
    test dense (trace x true a b) t ↔ a=b ∧ ∃k,t=visit*(5+k)+2109 := by
  rw [parity (c:=true) g]
  exact and_congr (by cases a <;> cases b <;> decide) Iff.rfl

theorem third (g : Prepared x 15) (a b dense : Bool) (t : Nat) :
    test dense (trace x false a b) t ↔ a≠b ∧ ∃k,t=visit*(5+k)+2109 := by
  rw [parity (c:=false) g]
  exact and_congr (by cases a <;> cases b <;> decide) Iff.rfl

end Rule30.TagRelay.Apex.Bobbin.Write
