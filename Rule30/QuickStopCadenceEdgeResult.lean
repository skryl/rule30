import Rule30.QuickStopCadenceEdgeBound
import Rule30.QuickStopFreeLeadWord
import Rule30.QuickStopFreeTraceStrip

/-! Exact eastern extent of eventual eleven-tick repetition on adjacent columns of any primed row. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Edge

open Lead

variable {x : Row} {k t : Nat} {i j : Int}

theorem west (e : i≤j) (h : ∀u,t≤u → ¬differs x j 11 u) :
    ∀u,t≤u → ¬differs x i 11 u := by
  intro u v m
  obtain ⟨d,_,b⟩ := propagate m (j-i).toNat
  rw [show i+↑(j-i).toNat=j by omega] at b
  exact h _ (by omega) b

theorem silent (a : Primed x) (p : ∀j,issued x j=false) (e : i≤19) (u : Nat) :
    pair (run x u) i=pair (run x (u+11)) i := by
  apply Classical.byContradiction
  apply west (x:=x) (t:=0) e _ u (by omega)
  intro t _ d
  apply d
  rw [(quiet a p t).1,(quiet a p (t+11)).1,rhythm,rhythm,
    show (t+11)%11=t%11 by omega]

private theorem post (q : Latched x) (t : Nat) :
    pair (run x t) 1=((0x78:Nat).testBit (t%11),(0x7af:Nat).testBit (t%11)) := by
  have m := ((q.aligned (t/11)).loop.2 (t%11) (by omega)).2
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at m
  exact Prod.ext (m 0 (by decide) (Or.inr (Or.inl (by decide)))) (q.read t).1

theorem issued_edge (a : Primed x) (g : First (issued x) k) :
    restores x i ↔ i≤1 := by
  constructor
  · rintro ⟨t,h⟩
    by_cases u : i=2
    · subst i
      obtain ⟨d,_,b⟩ := (a.break_at g).2.2 (t+arrival x k) (by omega)
      exact False.elim (b (congrArg Prod.snd (h _ (by omega))))
    apply Int.le_of_not_gt
    intro v
    have m := permanent (Map.loss a g rfl) (i-3).toNat
    rw [show 3+↑(i-3).toNat=i by omega] at m
    exact m ⟨t,h⟩
  intro l
  have h := a.first g
  have y := (a.armed.visit h.2).latch h.1
  let r := 11*(k+choice x k)+33
  rw [←run_add] at y
  have f (u : Nat) (e : r≤u) : ¬differs x 1 11 u := by
    intro d
    apply d
    rw [←Nat.add_sub_of_le e,Nat.add_assoc r (u-r) 11,run_add x r,run_add x r,post y,post y,
      show (u-r+11)%11=(u-r)%11 by omega]
  exact ⟨r,fun u e => Classical.byContradiction (west l f u e)⟩

/-- The last pair that ever settles on period eleven is at 19/20
if the clock recovers, and 1/2 otherwise. -/
theorem boundary (a : Primed x) (j : Int) :
    restores x j ↔ j≤1 ∨ (j≤19 ∧ recovers x) := by
  by_cases b : ∃ k,issued x k=true
  · obtain ⟨k,g⟩ := earliest b
    simp [issued_edge a g,a.exact.1.mpr b]
  have p (i : Nat) := Bool.eq_false_iff.mpr (fun h : issued x i=true => b ⟨i,h⟩)
  have r := Classical.byContradiction (fun h => b (a.exact.1.mp h))
  constructor
  · rintro ⟨t,h⟩
    right
    refine ⟨?_,r⟩
    apply Int.le_of_not_gt
    intro y
    obtain ⟨d,_,v⟩ := bound a (j-20).toNat t
    rw [show 20+↑(j-20).toNat=j by omega] at v
    exact v (h _ (by omega))
  intro q
  have s : j≤19 := by rcases q with h|h <;> omega
  exact ⟨0,fun u _ => silent a p s u⟩


theorem site21 (a : Primed x) (r : recovers x) (t : Nat) :
    ∃d,d<1013 ∧ run x (t+d) 21≠run x (t+d+11) 21 := by
  let k := max 3 ((t+10)/11)
  have v : 3≤k ∧ t≤11*k ∧ 11*k≤t+33 := by unfold k;omega
  have p (i : Nat) : issued x i=false :=
    Bool.eq_false_iff.mpr (fun y => a.exact.1.mpr ⟨i,y⟩ r)
  obtain ⟨j,l,h⟩ := variation a (fun i _ => p i) v.1
  exact ⟨11*(k+j)-t,by omega,by rwa [Nat.add_sub_of_le (by omega : t≤11*(k+j))]⟩

private theorem left_bit {b c : Row} (e : Trace.digit b i=Trace.digit c i) :
    b i=c i := by
  have q : ∀ a b c d : Bool, (if a then 2 else b.toNat)=(if c then 2 else d.toNat) →
      a=c := by decide +kernel
  exact q _ _ _ _ e

theorem compressed (a : Primed x) (n t : Nat) :
    ¬Trace.Same x x t (t+11) (21+↑n) (21+↑n) (1019+n) := by
  intro h
  have w := h.west n
  rw [show (21:Int)+↑n-↑n=21 by omega] at w
  obtain ⟨d,v,z⟩ := bound a 0 t
  have u := left_bit (w d (by omega))
  have s := left_bit (Trace.Same.left (n:=1018) w d v)
  rw [show t+11+d=t+d+11 by omega] at u s
  exact z (Prod.ext s u)

end Rule30.Quick.Stop.Free.Port.Cadence.Edge
