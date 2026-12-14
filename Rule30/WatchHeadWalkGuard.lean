import Rule30.WatchHeadWalkRelay

/-!
All positions above the parent remain unchanged through both parent
writes and the two pairs of dependent actions. The parent itself
retains its written value through each dependency interval. These
are statements for every 24-tick handoff, including the intermediate
ones at smaller addresses.
-/
namespace Rule30.HeadWalk

variable {x : Row} {t n k h j : Nat} {u b : Bool}

theorem divide (n i j : Nat) : level n (i+j)=level (level n i) j := by
  rw [level,level,level,Nat.div_div_eq_div_mul,Nat.mul_add,Nat.pow_add]

theorem protect (m : Layout) {n p : Nat} (a : level n k=level p k)
    (b : Bool) (d : k≤j) : record m n j b=record m p j b := by
  have z : level n j=level p j := by
    rw [show j=k+(j-k) by omega,divide,divide,a]
  rw [record,record,bit,bit,z]

theorem keep (m : Layout) (k h : Nat) (u : Bool) (b : Bool)
    (a : send k h u<n) (c : n≤send k h u+size (k+1)) (d : k+1≤j) :
    record m n j b=record m (send k h u+1) j b := by
  have y := sent k h u
  rw [Nat.mul_comm] at y
  have p := size_pos (k+1)
  apply protect _ (k:=k+1) _ _ d
  change n/size (k+1)=(send k h u+1)/size (k+1)
  rw [Nat.div_eq_of_lt_le (k:=packet h u) (by omega) (by rw [Nat.succ_mul];omega),
      Nat.div_eq_of_lt_le (k:=packet h u) (by omega) (by rw [Nat.succ_mul];omega)]

theorem present (k h : Nat) (u : Bool)
    (a : send k h u<n) (c : n≤send k h u+size (k+1)) :
    record mode n (k+1) (parent k)=u :=
  (keep mode k h u _ a c (Nat.le_refl _)).trans (transmit k h u).fresh

theorem retained (k h : Nat) (u : Bool) :
    let q := packet h u
    record mode (first k q) (k+1) (parent k)=u ∧
    record mode (last k q+1) (k+1) (parent k)=u := by
  obtain ⟨a,c⟩ := times k h u
  have p := size_pos k
  have d := scale k
  exact ⟨present k h u (by omega) (by omega),present k h u (by omega) (by omega)⟩

theorem between (k h : Nat) :
    send k h false=send k h true+size (k+1) := by
  have a := sent k h true
  have b := sent k h false
  rw [show packet h false=packet h true+1 by simp [packet,Nat.add_assoc],
    Nat.mul_succ] at b
  omega

/-- Above the parent the entire quotient stays equal to 2h over the
whole interval. h is unconstrained, even at enormous addresses. -/
theorem highPart (k h : Nat) (a : send k h true≤n)
    (b : n≤send k h false+size (k+1)) : level n (k+2)=2*h := by
  have t : send k h true+1=2*h*size (k+2)+size (k+1) := by
    rw [sent,show packet h true=8*h+1 by simp [packet],Nat.mul_succ,scale (k+1),
      Nat.mul_comm (size (k+1)) (8*h),←Nat.mul_assoc (2*h) 4,show 2*h*4=8*h by omega]
  have p := size_pos (k+1)
  have s : size (k+2)=4*size (k+1) := scale (k+1)
  rw [between] at b
  change n/size (k+2)=_
  apply Nat.div_eq_of_lt_le (by omega)
  rw [Nat.succ_mul]
  omega

theorem intact (m : Layout) (k h : Nat) (a : send k h true≤n)
    (b : n≤send k h false+size (k+1)) (j : Nat) (d : k+2≤j) (v : Bool) :
    record m n j v=record m (send k h true) j v :=
  protect m ((highPart k h a b).trans
    (highPart k h (Nat.le_refl _) (by rw [between];omega)).symm) v d

theorem payload (m : Layout) (k h j : Nat) (v : Bool)
    (a : send k h true≤n) (b : n≤send k h false+size (k+1)) :
    record m n (k+3+j) v=bit m (k+3) (h/2) j v := by
  have e : level n (k+3)=h/2 := by
    rw [show k+3=k+2+1 by omega,divide,highPart _ _ a b,level]
    omega
  rw [record,bit,bit,Nat.zero_add,divide,e]

theorem later (k h : Nat) (u : Bool) : h<send k h u := by
  have a := sent k h u
  have p := Nat.le_mul_of_pos_left (packet h u) (size_pos (k+1))
  have g : 4≤size (k+1) := by rw [scale];have := size_pos k;omega
  have d : size (k+1)≤size (k+1)*packet h u :=
    Nat.le_mul_of_pos_right _ (by unfold packet;split <;> omega)
  unfold packet at *
  omega

/-- Any parent address transmits both signs infinitely often on every
machine orbit, with the unbounded high data still present. -/
theorem Machine.recurs (h : Machine x t n) (k l : Nat) (u : Bool) :
    ∃ r v, l<r ∧ Machine (run x (24*r)) (t+24*r) (send k v u) ∧
      Change mode (send k v u) (k+1) (parent k) u ∧
      Change mode (last k (packet v u)) k (u ^^ owner k) (!u) := by
  let w := send k (n+l) u
  have p : n+l<w := later k (n+l) u
  refine ⟨w-n,n+l,by omega,?_,transmit _ _ _,(route _ _ _).2.2.2⟩
  have g := h.forever (w-n)
  rw [show n+(w-n)=w by omega] at g
  exact g

end Rule30.HeadWalk
