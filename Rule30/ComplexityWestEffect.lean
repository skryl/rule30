import Rule30.ComplexityWest

/-!
The writes at a later westbound register are sensitive to a single
change in an earlier register. The ordinary orbit is unmodified. The
second orbit in each comparison changes only that one site.

Use two start times separated by the target's half period. In every
window as long as the separation of the registers, at least one trial
changes a value of the target. This gives a uniform delay bound, even
when the two registers are many levels apart.
-/
namespace Rule30.Complexity.West
open BlankCode
set_option Elab.async false
set_option maxHeartbeats 800000

variable {x y : Row} {i j : Int} {h k t u : Nat}

/-- A finite propagation fact requiring only an adjacent pair of outputs. -/
theorem back (x y : Row) (j : Int) (u n : Nat)
    (e : ∀v, u≤v → v≤u+n → rim x v (j-1)=rim y v (j-1) ∧ rim x v j=rim y v j) :
    rim x u (j-1-↑n)=rim y u (j-1-↑n) := by
  induction n generalizing j with
  | zero => simpa using (e u (by omega) (by omega)).1
  | succ n ih =>
    rw [show j-1-↑(n+1)=j-1-1-↑n by omega]
    apply ih
    intro v l r
    have a := e v l (by omega)
    have b := (e (v+1) (by omega) (by omega)).2
    rw [follow,follow,a.1,a.2,Bool.xor_left_inj] at b
    exact ⟨by rwa [show j-1-1=j-2 by omega],a.1⟩

def invert (x : Row) (i : Int) : Row := fun j => if j=i then !x j else x j

theorem west (x : Row) (i : Int) (t : Nat) :
    ∀j<i, rim (invert x i) t j=rim x t j := by
  induction t with
  | zero =>
    intro j a
    simp [rim,run,invert,show j≠i by omega]
  | succ t ih =>
    intro j a
    rw [follow,follow,ih _ (by omega),ih _ (by omega),ih _ a]

theorem retained (s : Switch x h t i) (l : t≤u) (d : Nat) :
    rim (invert (rim x u) i) d i=(!rim x (u+d) i) := by
  induction d with
  | zero => simp [rim,run,invert]
  | succ d ih =>
    rw [←Nat.add_assoc,follow,follow,west _ i d _ (by omega),west _ i d _ (by omega),
        rim_add,s.low (by omega),ih,Bool.false_or,Bool.false_or]
    cases rim x (u+d) i <;> cases rim x (u+d) (i-2) <;> rfl

theorem sameWest (e : ∀a<j, x a=y a) (i : Int) (d : Nat) :
    ∀a<j, rim (invert x i) d a=rim (invert y i) d a := by
  induction d with
  | zero =>
    intro a l
    simp [rim,run,invert,e _ l]
  | succ d ih =>
    intro a l
    rw [follow,follow,ih _ (by omega),ih _ (by omega),ih _ l]

def Changed (x : Row) (i j : Int) (u d : Nat) :=
  rim (invert (rim x u) i) d j≠rim x (u+d) j

theorem forcedLow (r : Switch x k t j) (l : t≤u) (i : Int) (d : Nat)
    (a : ¬Changed x i j u (d+1)) (b : ¬Changed x i j (u+k) (d+1)) :
    rim (invert (rim x u) i) d (j-1)=false := by
  have g := sameWest (r.past u l) i d
  replace a := Classical.byContradiction (p:=rim (invert (rim x u) i) (d+1) j=rim x (u+(d+1)) j) a
  replace b := Classical.byContradiction (p:=rim (invert (rim x (u+k)) i) (d+1) j=rim x (u+k+(d+1)) j) b
  rw [show u+k+(d+1)=u+(d+1)+k by omega, r.flip (by omega)] at b
  rw [follow] at a b
  rw [←g (j-2) (by omega),←g (j-1) (by omega)] at b
  cases f : rim (invert (rim x u) i) d (j-1)
  · rfl
  · rw [f,Bool.true_or] at a b
    have no := a.symm.trans b
    cases v : rim x (u+(d+1)) j <;> rw [v] at no <;> contradiction

/-- If neither trial affects the target on a long enough time window,
the entire source change must have gone away. -/
theorem responds (s : Switch x h t i) (r : Switch x k t j)
    (lt : i<j) (l : t≤u) (d : Nat) :
    ∃v, d≤v ∧ v≤d+(j-i).toNat ∧ (Changed x i j u v ∨ Changed x i j (u+k) v) := by
  apply Classical.byContradiction
  intro bad
  have no (v : Nat) (a : d≤v) (b : v≤d+(j-i).toNat) :
      ¬Changed x i j u v ∧ ¬Changed x i j (u+k) v :=
    ⟨fun g => bad ⟨v,a,b,Or.inl g⟩,fun g => bad ⟨v,a,b,Or.inr g⟩⟩
  let n := (j-i-1).toNat
  have a := back (invert (rim x u) i) (rim x u) j d n (by
    intro v p q
    have f : v+1≤d+(j-i).toNat := by unfold n at q;omega
    have g := no (v+1) (by omega) f
    rw [forcedLow r l i v g.1 g.2,rim_add,r.low (by omega)]
    exact ⟨rfl,Classical.byContradiction (no v p (by omega)).1⟩)
  rw [show j-1-↑n=i by unfold n;omega,retained s l,rim_add] at a
  cases z : rim x (u+d) i <;> rw [z] at a <;> contradiction

/-- In particular there is a single launch date for which a one-site edit
changes the higher column at arbitrarily late ticks. -/
theorem recurring (s : Switch x h t i) (r : Switch x k t j)
    (lt : i<j) (l : t≤u) :
    ∃w, (w=u ∨ w=u+k) ∧ ∀d, ∃v, d≤v ∧ Changed x i j w v := by
  by_cases a : ∀d, ∃v, d≤v ∧ Changed x i j u v
  · exact ⟨u,Or.inl rfl,a⟩
  obtain ⟨n,b⟩ := Classical.not_forall.mp a
  refine ⟨u+k,Or.inr rfl,fun d => ?_⟩
  obtain ⟨v,p,_,f⟩ := responds s r lt l (d+n)
  exact ⟨v,by omega,f.resolve_left (fun z => b ⟨v,by omega,z⟩)⟩

end Rule30.Complexity.West
