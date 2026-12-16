import Rule30.DoubleRelayBobbinCrossCancel

/-! The disagreement sends the last X records to the erase half.
Their exact length gives the first empty command, including trailing
zeros inside the last record. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false

theorem frozen {p : CTS.Program} (c : CTS.Config p) (t u : Nat)
    (l : t≤u) (e : (iterateSource CTS.next c t).tape=[]) :
    (iterateSource CTS.next c u).tape=[] := by
  rw [show u=t+(u-t) by omega,Code.plus]
  generalize u-t=v
  generalize iterateSource CTS.next c t=q at e ⊢
  induction v with
  | zero => exact e
  | succ v ih => rw [iterateSource,show CTS.next q=q by rw [CTS.next,e]];exact ih

theorem wait {p : CTS.Program} (c : CTS.Config p) (d : Nat) (l : d<c.tape.length) :
    (iterateSource CTS.next c d).tape≠[] := by
  induction d generalizing c with
  | zero => exact List.length_pos_iff.mp l
  | succ d ih =>
    apply ih
    rw [CTS.next]
    cases u : c.tape with
    | nil => simp [u] at l
    | cons b w =>
      rw [u,List.length_cons] at l
      cases b <;> simp <;> omega

theorem haltsAfter {p : CTS.Program} (c : CTS.Config p) (t : Nat) :
    Halts CTS.next CTS.halted c ↔
      Halts CTS.next CTS.halted (iterateSource CTS.next c t) := by
  constructor
  · rintro ⟨u,e⟩
    exact ⟨u,by rw [CTS.halted,←Code.plus];exact frozen c u (t+u) (by omega) e⟩
  rintro ⟨u,e⟩
  exact ⟨t+u,by rw [Code.plus];exact e⟩

theorem last (a : Nat) :
    cost cancel ⟨true,a,0⟩=8*a := by
  simp [cost,ticks,mid,cancel,scale,expand]

theorem before (x y k d : Nat) (e : Gap x y (2^k*d)) (o : d%2=1) :
    clock cancel (pair x y) (k+2)=
      clock cancel (pair x y) (k+1)+8*((5*raised x k+1)/2) := by
  rw [total,(trigger _ _ _ _ e o).1,last]

theorem firstHit (x y k d : Nat) (h : 0<x) (e : Gap x y (2^k*d)) (o : d%2=1)
    (t : Nat) :
    (iterateSource CTS.next (first cancel (pair x y)) t).tape=[] ↔
      clock cancel (pair x y) (k+2)≤t := by
  obtain ⟨a,b⟩ := trigger x y k d e o
  let s := (5*raised x k+1)/2
  let z := clock cancel (pair x y) (k+1)
  have q : 0<s := by have := more x k h;unfold s;omega
  have f : clock cancel (pair x y) (k+2)=z+8*s := before _ _ _ _ e o
  constructor
  · intro m
    rw [f]
    apply Nat.le_of_not_gt
    intro l
    have g := frozen _ t (z+(8*s-1)) (by omega) m
    rw [Code.plus,show z=clock cancel (pair x y) (k+1) from rfl,reached,a] at g
    refine wait _ _ ?_ g
    change 8*s-1<(firstWord ⟨true,s,0⟩).length
    rw [(lengths _).1]
    change 8*s-1<8*s+4*0
    omega
  intro l
  exact frozen _ _ _ l (by rw [reached,b];rfl)

end Rule30.DoubleRelay.Bobbin.Cross
