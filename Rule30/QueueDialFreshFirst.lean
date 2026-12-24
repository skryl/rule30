import Rule30.QueueDialFreshAlarm

/-! Causal order of the alarm. Even a speculative continuation after the first empty command cannot produce an earlier report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

theorem beforeScan (n : Nat) (z : flow p w n=[]) (m : Nat)
    (h : Wake.localBit p w (Gauge.age p w n+Gauge.front p w n*4) m=true) :
    index p w n≤m := by
  apply Classical.byContradiction
  intro g
  let q := meter p w
  let j := Gauge.rank p w n
  let s := Gauge.age p w n+Gauge.front p w n*4
  have e : s=0+2^(j+1)*3 := by
    unfold s
    rw [standard p w n z,Gauge.front,Nat.pow_succ]
    unfold j;omega
  have b := Wake.entry p w n
  have a : Wake.carry p w s (m+1)=true := by
    apply (Wake.correct p w _ _ (by unfold s;omega)).mpr
    intro i y
    have t : q.tap (j+1)<i := by
      have u : -↑(index p w n+1:Nat)=q.tap (j+1) := identify p w n
      omega
    change q.row s i=q.x i
    rw [e,q.periodic 0 (j+1) 3 i t,q.zero]
  change Wake.localBit p w s m=true at h
  rw [Wake.stage,h] at a
  simp at a

theorem later (n : Nat) (e : ∀i<n,flow p w i≠[]) (z : flow p w n=[])
    (k : Nat) (f : n<k) (s m r : Nat) (u : Option Bool) (q : path p w k s m r u) :
    date p w n<Wake.clock s (m/2) := by
  induction k generalizing s m r u with
  | zero => omega
  | succ k ih =>
    obtain ⟨a,i,j,v,d,c,g,⟨l,t,⟨x,y,b,h,o,_,_,_,h'⟩,_,l'⟩,_,rfl⟩ := q
    have u := o.1
    by_cases t : n=k
    · subst k
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (route p w n _ _ _ _ e).mp g
      have b₁ := Wake.stroke p w n 0 2 x
      simp only [Nat.mul_zero,Nat.add_zero] at b₁
      have a₁ : x=Gauge.front p w n*4 := b₁.mp h
      subst x
      have a₂ := beforeScan p w n z m o.2.1
      have pos := Chase.positive p w n
      unfold date Wake.clock;omega
    have b₁ := ih (by omega) a i j v g
    unfold Wake.clock at *
    omega

theorem earliest (n : Nat) (e : ∀i<n,flow p w i≠[]) (z : flow p w n=[]) :
    hit p w n (index p w n) (date p w n) ∧
      ∀k m t,hit p w k m t →
        (n=k ∧ index p w n=m ∧ date p w n=t) ∨ date p w n<t := by
  refine ⟨(first p w n _ _ e).mpr ⟨z,rfl,rfl⟩,?_⟩
  intro k m t h
  rcases Nat.lt_trichotomy k n with g|g|g
  · have f := (first p w k m t (fun i l => e i (by omega))).mp h
    exact False.elim (e k g f.1)
  · subst k
    obtain ⟨_,rfl,rfl⟩ := (first p w n m t e).mp h
    exact .inl ⟨rfl,rfl,rfl⟩
  obtain ⟨s,a,r,old,d,q,j,rfl⟩ := h
  have u := later p w n e z k g _ _ _ _ q
  have v := j.1
  right
  unfold Wake.clock at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
