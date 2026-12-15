import Rule30.DoubleRelayBitsTrace

/-!
The uneven branch pattern is not a fixed cycle. On inputs (0,n)
the stationary detector accepts when the parity of the binary
digits below the leading one is zero. There is no eventual period.
-/
namespace Rule30.Two.RelayBits
open Feedback.Wall

theorem nonperiodic (p m : Nat) (pos : 0<p) :
    ¬ ∀ n≥m, parity (n+p)=parity n := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro f
    by_cases h : p%2=0
    · apply ih (p/2) (by omega) (by omega)
      intro n k
      have v := f (2*n) (by omega)
      rw [show 2*n+p=2*(n+p/2) by omega,even,even] at v;exact v
    let n := 2*(m+1)
    let k := n+p/2+1
    have e := f (2*n+1) (by unfold n;omega)
    have u := f (2*(n+1)) (by unfold n;omega)
    rw [show 2*n+1+p=2*k by unfold k;omega,even,unequal _ (by unfold n;omega)] at e
    rw [show 2*(n+1)+p=2*k+1 by unfold k;omega,unequal _ (by unfold k n;omega),
      even,e,Bool.not_not] at u
    unfold n at u
    rw [even,unequal _ (by omega)] at u
    cases h : parity (m+1) <;> simp [h] at u

theorem hit (n : Nat) (g : Bool) (l : 0<n) :
    detector.eventually (install 0 n g) ↔ parity n=false := by
  rw [← launch,← correct,classification,if_neg (by omega)]
  simp [gap]

theorem separates (p m : Nat) (g : Bool) (pos : 0<p) :
    ∃ n≥m, ¬(detector.eventually (install 0 n g) ↔ detector.eventually (install 0 (n+p) g)) := by
  apply Classical.byContradiction
  intro e
  apply nonperiodic p (m+1) pos
  intro n h
  have v : detector.eventually (install 0 n g) ↔ detector.eventually (install 0 (n+p) g) :=
    Classical.byContradiction (fun k => e ⟨n,by omega,k⟩)
  rw [hit _ _ (by omega),hit _ _ (by omega)] at v
  cases r : parity n <;> cases s : parity (n+p) <;> simp_all

def contains (a : Stage) : ListStep → Prop
  | [] => True
  | (t,c)::cs => (c.pc=.branch → t=4 ∧ a.left=2*a.magnitude ∧ 0<a.left) ∧ contains a cs

private theorem member {a : Stage} {t : Nat} {c : Config PC} {xs : ListStep}
    (l : contains a xs) (v : find t xs=some c) (h : c.pc=.branch) :
    t=4 ∧ a.left=2*a.magnitude ∧ 0<a.left := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    obtain ⟨j,p⟩ := q
    rw [find] at v
    split at v
    · rename_i e;subst j
      have eq := Option.some.inj v;subst p
      exact l.1 h
    exact ih l.2 v

set_option maxHeartbeats 1000000 in
private theorem checked (a : Stage) (g : Bool) :
    (a.source g).pc≠.branch ∧ contains a (trace a g) := by
  cases a
  case' pair x y => cases x <;> cases y
  case' second r u => cases r <;> cases u
  all_goals
    cases g <;>
      simp [trace,labels,contains,Stage.times,Stage.initial,Stage.more,
        Stage.head,Stage.credit,Stage.payment,Stage.source,Stage.left,Stage.magnitude,
        Choice.select,config,Two.step,program,dec,inc,endPC,RelayRate.rate,Nat.mul_succ] <;> omega

private theorem checkpoint_branch {a : Stage} {g : Bool} {t : Nat} {c : Config PC}
    (v : checkpoint a g t=some c) (h : c.pc=.branch) : t=4 ∧ a.left=2*a.magnitude ∧ 0<a.left := by
  rw [checkpoint] at v
  split at v
  · have e := Option.some.inj v;subst c;exact False.elim ((checked a g).1 h)
  exact member (checked a g).2 v h

theorem only (x y : Nat) (g : Bool) {t b : Nat} {c : Config PC}
    (ht : t≤1040*slots x y+8) (hb : Choice.Index.tag (extent x y)+t≤b)
    (v : current (run (install x y g) t) b=some c) (h : c.pc=.branch) :
    ∃ w, Prefix (gap x y) w ∧ t=1040*(slots x y-2*w)+4 := by
  rw [← launch,RelayBits.exact _ _ _ ht hb] at v
  have l := checkpoint_branch v h
  let k := t/1040
  obtain ⟨_,r,_,_,_⟩ := atPass x y g k (by unfold k;omega)
  have q := r.size
  have a := r.valid
  have p : Prefix (gap x y) (phase x y k).magnitude := by
    have f : (phase x y k).left=2*(phase x y k).magnitude := l.2.1
    have pos : 0<(phase x y k).left := l.2.2
    generalize phase x y k=j at f a pos ⊢
    cases j
    case' pair i j =>
      rw [Stage.left,upper,span,Stage.magnitude] at f
      rw [Stage.left,upper,span] at pos
      change gap i j=gap x y at a
      omega
    case' collect r u => rw [Stage.left,Stage.magnitude] at f;omega
    case' done =>
      rw [Stage.left] at pos
      omega
    all_goals exact a
  exact ⟨_,p,by unfold k at *;omega⟩

theorem Prefix.complete (s : Nat → Bool) (n w : Nat) (p : Prefix (code s n) w) :
    ∃ i≤n, w=code s i := by
  induction n with
  | zero =>
    cases p with
    | first => exact ⟨0,by decide,rfl⟩
    | deeper h => have := h.bounds;rw [code] at this;omega
  | succ n ih =>
    cases p with
    | first => exact ⟨n+1,by omega,rfl⟩
    | deeper h =>
      rw [half] at h
      obtain ⟨i,l,e⟩ := ih h
      exact ⟨i,by omega,e⟩

theorem exhaustive (s : Nat → Bool) (n p : Nat) (g : Bool)
    (b : Nat) (hb : Choice.Index.tag (extent (x s n p) (y s n p))+
      ↑(1040*slots (x s n p) (y s n p)+8:Nat)≤b) :
    let a := x s n p
    let d := y s n p
    let z := install a d g
    ∀ t≤1040*slots a d+8, ∀ c : Config PC, c.pc=PC.branch →
      (current (run z t) b=some c ↔
       ∃ i≤n, t=1040*(slots a d-2*code s i)+4 ∧ c=branch (code s i) (s i)) := by
  intro a d z t ht c hc
  constructor
  · intro v
    obtain ⟨w,hw,e⟩ := only a d g ht (b:=b) (by unfold a d at *;omega) v hc
    rw [difference] at hw
    obtain ⟨i,l,rfl⟩ := Prefix.complete s n w hw
    refine ⟨i,l,e,?_⟩
    rw [e] at v
    exact Option.some.inj (v.symm.trans ((prescribed s n p g b hb).1 i l).1)
  rintro ⟨i,l,rfl,rfl⟩
  exact ((prescribed s n p g b hb).1 i l).1

end Rule30.Two.RelayBits
