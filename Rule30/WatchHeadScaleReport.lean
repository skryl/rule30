import Rule30.WatchHeadScaleChannel

/-!
The first nonzero triple around the origin is 101 on a match and
100 or 001 otherwise. The center one tick later is therefore the
complement of the answer. Neither order of the lengths is assumed.
-/
namespace Rule30.HeadScale
open HeadCompare (blank)
open HeadCascade (nor equal)

structure Report (v : Row) (t : Nat) (e : Bool) : Prop where
  before : ∀ m<t, ∀ i, -1≤i → i≤1 → run v m i=false
  present : (run v t (-1) || run v t 1)=true
  center : run v t 0=false
  answer : (run v t (-1) && run v t 1)=e

variable {v : Row} {c : Input} {q e : Bool} {t : Nat}

theorem Report.emit (h : Report v t e) : run v (t+1) 0=(!e) := by
  rw [run,step,h.center,←h.answer,show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide]
  have a := h.present
  cases p : run v t (-1) <;> cases r : run v t 1 <;> simp [p,r] at a <;> rfl

theorem Report.unique (h : Report v t e) {s : Nat} (a : Report v s q) :
    t=s ∧ e=q := by
  have no {i j : Nat} {x y : Bool} (u : Report v i x) (w : Report v j y) : j≤i := by
    by_cases g : j≤i
    · exact g
    have b := u.present
    rw [w.before _ (by omega) _ (by decide) (by decide),
      w.before _ (by omega) _ (by decide) (by decide)] at b
    contradiction
  have l := no h a
  have r := no a h
  exact ⟨by omega,by rw [←h.answer,←a.answer,show t=s by omega]⟩

namespace Channel

theorem left_first (h : Channel v c q) (a : c.low≤c.high) :
    Report v (c.gate-1) (if c.high=c.low then q else false) := by
  have b : v (HeadCascade.right 0 c.high)=nor (!q) false := by
    simpa [nor] using h.source
  obtain ⟨g,d,l,z⟩ := (h.ordered a).detect b
  rw [HeadCascade.test] at z
  simp [nor] at d l z
  exact ⟨by simpa [Input.gate] using g,by rw [Input.gate,d];rfl,l,
    by rw [Input.gate,d,Bool.true_and];simpa using z⟩

private theorem nearest (h : Channel v c q) :
    ∃ k : Nat, k≤10 ∧ v (c.source+↑k)=true ∧
      ∀ i, c.marker<i → i<c.source+↑k → v i=false := by
  obtain ⟨j,hj,b⟩ := h.beacon
  let f := fun i : Nat => v (c.source+i)
  obtain ⟨l,p,z⟩ := Odometer.first_spec f j
  let k := Odometer.first f j
  have a : f k=true := by
    cases r : f k
    · have u : k=j := z r
      rw [u] at r
      exact r.symm.trans b
    rfl
  refine ⟨k,Nat.le_trans l hj,a,?_⟩
  intro i d g
  by_cases y : i<c.source
  · exact h.gap i d y
  have r : f (i-c.source).toNat=false := p _ (by change _<k;omega)
  rwa [show f (i-c.source).toNat=v i by unfold f;rw [show c.source+↑(i-c.source).toNat=i by omega]] at r

theorem right_first (h : Channel v c q) (a : c.high<c.low) :
    ∃ k : Nat, k≤10 ∧
      Report v (c.source.toNat+k-1) false := by
  obtain ⟨k,hk,b,g⟩ := h.nearest
  have sep : c.source+2048≤ -c.marker := by
    simp [Input.source,Input.marker,HeadCascade.left,HeadCascade.right,
      HeadCascade.flight,HeadCascade.base]
    omega
  have u := c.geometry
  let t := c.source.toNat+k-1
  have eq : (1:Int)+↑t=c.source+↑k := by unfold t;omega
  have r : run v t 1=true := by
    have y := HeadBoundary.clear (x:=v) (t:=t) (j:=1-↑t) (by omega)
      (fun i d z => g i (by omega) (by omega))
    rw [Int.sub_add_cancel,g _ (by omega) (by omega),
      show 1-↑t+2*↑t=c.source+↑k by omega,b] at y
    exact y
  have l (i : Int) (d : -1≤i) (w : i≤0) : run v t i=false :=
    blank _ _ _ (fun j lo hi => g j (by omega) (by omega))
  refine ⟨k,hk,?_,?_,l 0 (by decide) (by decide),?_⟩
  · intro m hm i d w
    change m<t at hm
    exact blank _ _ _ (fun j lo hi => g j (by omega) (by omega))
  · change (run v t (-1) || run v t 1)=true
    simp [r]
  change (run v t (-1) && run v t 1)=false
  rw [l _ (by decide) (by decide)];rfl

theorem report (h : Channel v c q) :
    ∃ t, Report v t (if c.high=c.low then q else false) := by
  by_cases a : c.low≤c.high
  · exact ⟨_,h.left_first a⟩
  obtain ⟨k,_,b⟩ := h.right_first (by omega)
  rw [if_neg (by omega)]
  exact ⟨_,b⟩

end Channel
end Rule30.HeadScale
