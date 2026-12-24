import Rule30.CouplerStripeSwitchRegisterLoop
import Rule30.CouplerStripeSwitchRegisterTrigger

/-! Four unbounded counts choose a reversible conditional write.
One tick later the result and its retained control bit feed a
nonlinear second write to a third physically independent bit. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem uniqueFirst {x : Row} {t u : Nat} (a : first x t) (b : first x u) : t=u := by
  have d : ¬(u<t) := fun e => a.2 _ e b.1
  have e : ¬(t<u) := fun l => b.2 _ l a.1
  omega

namespace Race

variable (r : Race) (w : Nat) (m : Row)

theorem hasFirst : first (r.seed w m) (r.date w-11) :=
  ((r.comes w).trigger w m).1

theorem result (t : Nat) (h : first (r.seed w m) t) :
    let x := r.seed w m
    let p := r.selected
    let a := m 307
    let b := m 306
    let c := m 305
    read x t=marker p ∧ wires (right x t)=p ∧
    values (right x (t+11))=(a,b ^^ gate p a,c ^^ update p a b) ∧
    right x (t+12) 305=(c ^^ next p a b) := by
  have z : 490≤r.date w := (r.comes w).bound
  dsimp only
  rw [uniqueFirst h (r.hasFirst w m),show r.date w-11+11=r.date w by omega,
    show r.date w-11+12=r.date w+1 by omega]
  obtain ⟨_,a,b⟩ := (r.comes w).trigger w m
  exact ⟨a,b,r.answer w m⟩

theorem repeats (k : Nat) :
    let x := r.seed w m
    let t := r.period w*k
    let d := r.date w-11
    (∀j : Int,305-↑w≤j → j≤307 → right x t j=m j) ∧
    (∀i,read x (t+i)=read x i) ∧
    hit x (t+d) ∧ (∀u,u<d → ¬hit x (t+u)) ∧
    values (right x (t+(d+11)))=(m 307,m 306 ^^ gate r.selected (m 307),
      m 305 ^^ update r.selected (m 307) (m 306)) ∧
    right x (t+(d+12)) 305=(m 305 ^^ next r.selected (m 307) (m 306)) := by
  dsimp only
  have f := r.hasFirst w m
  have g := r.result w m _ f
  have e : ∀i,read (r.seed w m) (r.period w*k+i)=read (r.seed w m) i := by
    intro i
    apply Arrival.encode
    intro j _
    exact r.every w m k i _ (by omega)
  refine ⟨?_,e,?_,?_,?_,?_⟩
  · intro j l u
    rw [(r.loop w m).times k j l,r.old w m j l u]
  · rw [hit,e]
    exact f.1
  · intro u b
    rw [hit,e]
    exact f.2 u b
  · rw [values,r.every w m k _ 307 (by omega),r.every w m k _ 306 (by omega),
      r.every w m k _ 305 (by omega)]
    exact g.2.2.1
  rw [r.every w m k _ 305 (by omega)]
  exact g.2.2.2

end Race

end Rule30.WriteChain.Switch.Register
