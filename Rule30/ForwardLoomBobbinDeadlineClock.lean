import Rule30.ForwardLoomBobbinDeadline

/-! Track a cubic timer through every intermediate two-sweep step,
including the interval where its center is dormant between two
shorter independent timers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
open Cubic

def Waiting (n : Nat) (u : Tape) :=
  ∀t,t<n → ∃v,Runs (2*t) u v ∧ Awake v

structure Prepared (n : Nat) (b : Box) : Prop where
  good : Good n b
  left : Soft b.left
  right : Soft b.right
  waiting : ∀i,0<i → Waiting n (Cubic.load b i)

variable {m n : Nat} {a b : Box}

theorem softMiddle (g : Prepared n b) (i : Nat) : Soft (Cubic.middle b i) :=
  (g.left.join (blank i)).join g.right

theorem atStart (l : Soft b.left) (r : Soft b.right) {i : Nat} (p : 0<i) :
    Awake (Cubic.load b i) := by
  rw [Cubic.load,List.append_assoc]
  apply close ((l.join (blank i)).join r)
  simp [Cubic.middle,Cubic.zeros,show i≠0 by omega]

theorem softWrap (l r : Tape) : Soft (wrap l r).left ∧ Soft (wrap l r).right :=
  ⟨(encodes l).join (by unfold Soft;decide),Soft.join (by unfold Soft;decide) (encodes r)⟩

theorem unwrap (l r : Tape) (i : Nat) :
    Runs 2 (Cubic.load (wrap l r) i) (l++Cubic.zeros i++r) := by
  simpa only [Cubic.load,Cubic.middle,wrap,List.append_assoc] using
    ((((recode l).2.join (center i)).join (recode r).2).close)

theorem wrapped (l r : Tape) (g : Good (n+1) (wrap l r))
    (h : ∀i,0<i → Waiting n (l++Cubic.zeros i++r)) : Prepared (n+1) (wrap l r) := by
  obtain ⟨ll,rr⟩ := softWrap l r
  refine ⟨g,ll,rr,?_⟩
  intro i p t less
  cases t with
  | zero => exact ⟨_,rfl,atStart ll rr p⟩
  | succ t =>
    obtain ⟨u,v,w⟩ := h i p t (by omega)
    rw [Nat.mul_succ,Nat.add_comm _ 2]
    exact ⟨u,(unwrap l r i).chain v,w⟩

theorem zero : Prepared 1 base := by
  have l : Soft base.left := by unfold Soft;decide
  have r : Soft base.right := by unfold Soft;decide
  refine ⟨initial,l,r,?_⟩
  intro i p t less
  rw [show t=0 by omega]
  exact ⟨_,rfl,atStart l r p⟩

theorem advance (g : Prepared n b) : Prepared (n+1) (wait b) := by
  apply wrapped _ _ (more g.good)
  intro i p
  simpa only [Cubic.load,Cubic.middle,List.append_assoc] using g.waiting i p

theorem combine (f : Prepared m a) (g : Prepared n b) :
    Prepared (m+n+1) (merge a b) := by
  apply wrapped _ _ (Cubic.combine f.good g.good)
  intro i p t less
  let center := Cubic.middle b i
  have stay (d : Nat) : Runs (2*d) center center :=
    ((g.good.left.join (low_zero i)).join g.good.right).keep d
  have eq : (Cubic.load a 1++b.left)++Cubic.zeros i++(b.right++Cubic.load a 4)=
      (Cubic.load a 1++center)++Cubic.load a 4 := by
    simp only [center,Cubic.middle,List.append_assoc]
  rw [eq]
  by_cases h : t<m
  · obtain ⟨u,x,y⟩ := f.waiting 1 (by decide) t h
    obtain ⟨v,c,d⟩ := f.waiting 4 (by decide) t h
    exact ⟨_,(x.append (stay t)).append c,(y.join (softMiddle g i).ready).join d.1⟩
  have first : Runs (2*m) ((Cubic.load a 1++center)++Cubic.load a 4) (Cubic.load b i) :=
    ((f.good.runs 1).append (stay m)).append (f.good.runs 4)
  obtain ⟨u,x,y⟩ := g.waiting i p (t-m) (by omega)
  rw [show 2*t=2*m+2*(t-m) by omega]
  exact ⟨u,first.chain x,y⟩

theorem prepared (k : Nat) : Prepared (k+1) (clock k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [clock];exact zero
    | 1 => rw [clock];exact advance zero
    | j+2 =>
      rw [clock,show j+2+1=j/2+1+(j-j/2+1)+1 by omega]
      exact combine (ih _ (by omega)) (ih _ (by omega))

theorem waiting (n i : Nat) (p : 0<i) : Waiting n (release n i) := by
  cases n with
  | zero => intro t h;omega
  | succ k => exact (prepared k).waiting i p

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Deadline
