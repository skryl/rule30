import Rule30.Basic

/-! A fixed western half-row restored every H ticks can supply a
constant high on a periodic path. It suffices that one initial cell
between -H and H-1 is high. The table can be computed from the west
alone, with H entries, all in [-4H,-1]. No test of live data is used
in choosing the path. -/
namespace Rule30.Penta.Toll.Swift.Guard
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x z : Row} {H t : Nat}

/-- A high immediately east of a sufficiently long zero block
travels west at unit speed for the duration of this cone. -/
theorem front (x : Row) (t : Nat) (i : Int)
    (h : ∀j, i-t≤j → j<i+t → x j=false) :
    run x t i=x (i+t) := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    rw [run,step,ih _ (by intros;apply h <;> omega),ih _ (by intros;apply h <;> omega),
      ih _ (by intros;apply h <;> omega),h (i-1+t) (by omega) (by omega),
      h (i+t) (by omega) (by omega),show i+1+t=i+↑(t+1:Nat) by omega]
    simp [localRule]

theorem clear (x : Row) (t : Nat) (i : Int)
    (h : ∀j, i-t≤j → j≤i+t → x j=false) :
    run x t i=false := by
  rw [front _ _ _ (by intros;apply h <;> omega)]
  apply h <;> omega

/-- If the west is restored, a long blank stretch immediately to
the west of the observation zone would force that zone to be blank. -/
theorem gap (x : Row) (H : Nat)
    (restored : ∀i : Int,i<0 → run x H i=x i)
    (dark : ∀i : Int,-3*(H:Int)≤i → i< -(H:Int) → x i=false) :
    ∀i : Int,-(H:Int)≤i → i<H → x i=false := by
  have stretch (j : Nat) (b : j≤2*H) :
      ∀i : Int,-3*(H:Int)≤i → i< -(H:Int)+j → x i=false := by
    induction j with
    | zero => simpa using dark
    | succ j ih =>
      intro i l u
      by_cases a : i< -(H:Int)+j
      · exact ih (by omega) i l a
      have e := front x H (i-H) (by intro m d f;apply ih (by omega) <;> omega)
      rw [restored _ (by omega),Int.sub_add_cancel] at e
      rw [←e]
      apply ih (by omega) <;> omega
  intro i l u
  exact stretch (2*H) (by omega) i (by omega) (by omega)

def Restores (x z : Row) (H : Nat) :=
  ∀ k : Nat, ∀i : Int, i<0 → run x (H*k) i=z i

def Starts (x : Row) (H : Nat) :=
  ∃i : Int,-(H:Int)≤i ∧ i<H ∧ x i=true

theorem seed (h : Restores x z H) (a : Starts x H) :
    ∃i : Int, -3*(H:Int)≤i ∧ i< -(H:Int) ∧ run x H i=true := by
  have eq (i : Int) (l : i<0) : run x H i=x i := by
    simpa [run] using (h 1 i l).trans (h 0 i l).symm
  apply Classical.byContradiction
  intro neg
  obtain ⟨i,l,u,b⟩ := a
  have r := gap x H eq (by
    intro j d f
    apply Bool.eq_false_iff.mpr
    intro g
    exact neg ⟨j,d,f,(eq j (by omega)).trans g⟩) i l u
  rw [r] at b
  contradiction

/-- Evaluate only the fixed western row when forming the lookup table. -/
def search (y : Row) (r : Nat) : Nat → Int
  | 0 => -1-(r:Int)
  | n+1 => if y (-2-(r:Int)-n) then -2-(r:Int)-n else search y r n

theorem found (y : Row) (r n : Nat)
    (a : ∃i : Int,-1-(r:Int)-n≤i ∧ i< -(r:Int) ∧ y i=true) :
    let j := search y r n;
    -1-(r:Int)-n≤j ∧ j< -(r:Int) ∧ y j=true := by
  induction n with
  | zero =>
    obtain ⟨i,l,u,b⟩ := a
    rw [show i= -1-(r:Int) by omega] at b
    simp only [search]
    exact ⟨by omega,by omega,b⟩
  | succ n ih =>
    simp only [search]
    split
    · rename_i b
      exact ⟨by omega,by omega,b⟩
    · rename_i b
      obtain ⟨i,l,u,c⟩ := a
      have d : i≠ -2-(r:Int)-n := fun e => b (e ▸ c)
      obtain ⟨p,q,g⟩ := ih ⟨i,by omega,u,c⟩
      exact ⟨by omega,q,g⟩

def site (z : Row) (H t : Nat) : Int :=
  let r := t%H
  search (run z r) r (4*H-r-1)

theorem agrees (x z : Row) (r : Nat) (j : Int) (b : j+r<0)
    (h : ∀i : Int,i<0 → x i=z i) : run x r j=run z r j := by
  induction r generalizing j with
  | zero => exact h _ (by omega)
  | succ r ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem signal (h : Restores x z H) (a : Starts x H) (t : Nat) :
    -4*(H:Int)≤site z H t ∧ site z H t<0 ∧ run x t (site z H t)=true := by
  have pos : 0<H := by obtain ⟨i,l,u,_⟩ := a;omega
  let r := t%H
  have small : r<H := Nat.mod_lt _ pos
  have e (j : Int) (b : j+r<0) : run x t j=run z r j := by
    have u : run x (H*(t/H)+r) j=run z r j := by
      rw [run_add]
      exact agrees _ _ _ _ b (h _)
    rwa [show H*(t/H)+r=t from Nat.div_add_mod t H] at u
  obtain ⟨i,l,u,g⟩ := seed h a
  have b : ∃j : Int,-1-(r:Int)-↑(4*H-r-1:Nat)≤j ∧ j< -(r:Int) ∧ run z r j=true := by
    apply Classical.byContradiction
    intro neg
    have d := clear (run x r) (H-r) i (by
      intro j lo hi
      rw [agrees _ z _ _ (by omega) (by simpa [run] using h 0)]
      exact Bool.eq_false_iff.mpr fun c => neg ⟨j,by omega,by omega,c⟩)
    rw [←run_add,Nat.add_sub_of_le (by omega : r≤H),g] at d
    contradiction
  have f := found (run z r) r (4*H-r-1) b
  change -1-(r:Int)-↑(4*H-r-1:Nat)≤site z H t ∧ site z H t< -(r:Int) ∧
    run z r (site z H t)=true at f
  exact ⟨by omega,by omega,(e _ (by omega)).trans f.2.2⟩

end Rule30.Penta.Toll.Swift.Guard
