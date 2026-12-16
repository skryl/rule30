import Rule30.DoubleRelayBobbinTrackPostGlintForce

/-! At every restart a quiet interval is short enough to exclude
the permanent discrepancy. No external clock or stored samples
are used by the five-site detector. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint
open Rank (phase block)
set_option Elab.async false

private theorem recover (a b : Int) (lane : a%7=0) (parity : a%2=b%2)
    (eq : ∀i : Fin 6,base (a-1-i.val)=base (b-1-i.val)) : base a=base b := by
  have f : ∀j k : Fin 28, j.val%7=0 → j.val%2=k.val%2 →
      (∀i : Fin 6,base ((j.val:Int)-1-i.val)=base ((k.val:Int)-1-i.val)) →
      base j.val=base k.val := by decide +kernel
  let j : Fin 28 := ⟨(a%28).toNat,by omega⟩
  let k : Fin 28 := ⟨(b%28).toNat,by omega⟩
  have z : (j.val : Int)=a%28 := by unfold j;simp;omega
  have y : (k.val : Int)=b%28 := by unfold k;simp;omega
  rw [same (i:=a) (j:=j.val) (by omega),same (i:=b) (j:=k.val) (by omega)]
  apply f _ _ (by omega) (by omega)
  intro i
  rw [same (j:=a-1-i.val) (by omega),same (i:=(k.val:Int)-1-i.val) (j:=b-1-i.val) (by omega)]
  exact eq i

variable {x : Row} {d s r : Nat}

/-- The detector reports again in every indicated closed interval,
even if the entire eastern continuation differs at contact. -/
theorem again (h : Contact x d s) (a : d≤r) :
    ∃t,r≤t ∧ t+d≤2*r+27 ∧ alarm x t=true := by
  apply Classical.byContradiction
  intro no
  have silence : Silent x r (2*r+27-d) := by
    intro t l u
    cases e : alarm x t
    · rfl
    exact False.elim (no ⟨t,l,by omega,e⟩)
  let t := r+10
  let j := front d t
  let p := phase (block x t)
  have z : j=9+↑d-↑r-10 := by unfold j front t;omega
  have e := travel h (t:=t) (by unfold t;have := h.before;omega)
  have matchAt (i : Int) (l : j-6≤i) (u : i≤j) : run x t i=tide p i := by
    have w := exposed silence (t:=t) (k:=(-i).toNat) (by unfold t;omega) (by unfold t;omega)
    rw [show -↑(-i).toNat=i by omega] at w
    exact w
  have sameAt : tide t j=tide p j := by
    apply recover
    · have := h.lane
      unfold t
      omega
    · omega
    intro i
    have b := i.isLt
    have v : run x t (j-1-i.val)=tide t (j-1-i.val) := e.1 _ (by change _<j;omega)
    have w := v.symm.trans (matchAt (j-1-i.val) (by omega) (by omega))
    rw [show j-6*↑t-1-i.val=j-1-↑i.val-6*↑t by omega,
        show j-6*↑p-1-i.val=j-1-↑i.val-6*↑p by omega]
    exact w
  exact e.2 ((matchAt j (by omega) (by omega)).trans sameAt.symm)

theorem restart (h : Contact x d s) (r : Nat) :
    ∃t,r≤t ∧ alarm x t=true := by
  by_cases l : d≤r
  · obtain ⟨t,b,_,e⟩ := again h l
    exact ⟨t,b,e⟩
  exact ⟨d,by omega,hit h⟩

/-- One mismatch at an eligible initial site. No later bit is checked. -/
theorem launched (n : Nat) (w : ∀j : Int,j<14+7*↑n → x j=base j)
    (b : x (14+7*↑n)≠base (14+7*↑n)) :
    Contact x (5+7*n) 0 := by
  refine ⟨by omega,by omega,?_⟩
  have z : base=tide 0 := by funext j;simp [tide]
  rw [Edge,show front (5+7*n) 0=14+7*↑n by unfold front;omega,←z,run]
  exact ⟨w,b⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint
