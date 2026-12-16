import Rule30.TrackLyricWestRapidRank

/-! Even restricted to genuinely compiled inputs of any one fixed
CM2 table, the exact survey cannot use a finite-state scheduler that
ignores the off-schedule cells. With initial counters up to M, it
already needs strictly more than M/5 states. -/
namespace Rule30.TrackLyric.West.Rapid.Code
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 1800

theorem cover (i : Nat) :
    ∃y : Nat,y≤i ∧ 11^i≤13^y ∧ 13^y<13*11^i := by
  induction i with
  | zero => exact ⟨0,by decide,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨y,d,g,f⟩ := ih
    by_cases u : 11^(i+1)≤13^y
    · exact ⟨y,by omega,u,Nat.lt_of_lt_of_le f (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))⟩
    refine ⟨y+1,by omega,?_,?_⟩
    · rw [Nat.pow_succ,Nat.pow_succ];omega
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge u) (by decide)

theorem band (b : Two.CM.Table) (M x : Nat) (l : x≤M) :
    ∃y,y≤M ∧ Half.rank b M 0≤Half.rank b x y ∧ Half.rank b x y<Half.rank b M 0+5 := by
  obtain ⟨y,d,g,f⟩ := cover (M-x)
  let A := 7^Universal.data (Two.CM.program b)*11^x
  have pos : 0<A := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have h : A*11^(M-x)=Half.amount b M 0 := by
    rw [Half.formula,Nat.pow_zero,Nat.mul_one]
    unfold A
    rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le l]
  have e : A*13^y=Half.amount b x y := (Half.formula b x y).symm
  have r := Nat.mul_le_mul_left A g
  have s := Nat.mul_lt_mul_of_pos_left f pos
  rw [h,e] at r
  rw [e,Nat.mul_left_comm A 13,h] at s
  have o := Half.odd b M 0
  have t : Half.amount b M 0≠0 := by omega
  have z : Half.amount b x y≠0 := by omega
  refine ⟨y,by omega,?_,?_⟩
  · exact (Nat.le_log2 z).mpr (Nat.le_trans ((Nat.le_log2 t).mp (Nat.le_refl _)) r)
  have u : Half.amount b M 0<2^(Half.rank b M 0+1) := Nat.lt_log2_self
  apply (Nat.log2_lt z).mpr
  rw [show Half.rank b M 0+5=4+(Half.rank b M 0+1) by omega,
    Nat.pow_add,show (2:Nat)^4=16 by rfl]
  omega

variable {domain : Word → Prop} {N M : Nat}

theorem finiteBound (b : Two.CM.Table) (S : Scheduler Fixed.source domain (Fin N)) (M : Nat)
    (compiled : ∀x y,x≤M → y≤M → domain (tape b x y)) : M<5*N := by
  apply Nat.lt_of_not_ge
  intro l
  let x := fun i => min i M
  have good (i : Nat) : x i≤M := Nat.min_le_right _ _
  let y := fun i => Classical.choose (band b M (x i) (good i))
  have choose (i : Nat) : y i≤M ∧ Half.rank b M 0≤Half.rank b (x i) (y i) ∧
      Half.rank b (x i) (y i)<Half.rank b M 0+5 :=
    Classical.choose_spec (band b M (x i) (good i))
  let w := fun i => tape b (x i) (y i)
  let d := fun i => (w i).length-1
  let state := fun i => S.state (w i) (cut Fixed.source (d i))
  let rank := fun i => Half.rank b (x i) (y i)
  let key := fun i => 5*(state i).val+(rank i-Half.rank b M 0)
  have bound (i : Nat) : key i<5*N := by
    have := (state i).isLt
    have := choose i
    unfold key rank
    omega
  obtain ⟨i,j,a,g,r⟩ := Cascade.duplicate (5*N) key bound
  have m : rank i=rank j ∧ state i=state j := by
    have ci := choose i
    have cj := choose j
    unfold key rank at r
    unfold rank
    exact ⟨by omega,Fin.ext (by omega)⟩
  have z : (w i).length=(w j).length := length b m.1
  have eq : d i=d j := by unfold d;rw [z]
  have di : (w i).length=d i+1 := by
    have h : 0<(w i).length := loaded ..
    unfold d
    omega
  have c := m.2
  unfold state at c
  rw [←eq] at c
  have v (i : Nat) : domain (w i) := compiled _ _ (good i) (choose i).1
  have e := identifies S (v i) (v j) di (z.symm.trans di) c
  have r := remove b e
  unfold x at r
  omega

theorem noFinite (b : Two.CM.Table) (N : Nat) (domain : Word → Prop)
    (compiled : ∀x y,domain (tape b x y)) : ¬Nonempty (Scheduler Fixed.source domain (Fin N)) := by
  rintro ⟨S⟩
  exact Nat.lt_irrefl _ (finiteBound b S (5*N) (fun x y _ _ => compiled x y))

end Rule30.TrackLyric.West.Rapid.Code
