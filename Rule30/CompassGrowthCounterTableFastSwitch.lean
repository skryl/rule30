import Rule30.CompassGrowthCounterTableFastLoop

/-!
Every edit uses the same fast observer, including its failure path.
The suffix check fails exactly when it includes the edited cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
open Ruler (frame add)
open Scale.Fresh (Ready)

variable {k : Nat} {p : Program k} {c : State k} {u : Window}

theorem padded (p : Program k) (v : Window) (h : Ready v.data (-↑v.width))
    {n : Nat} (a : v.width≤n) :
    let w : Window := ⟨v.data,n⟩
    accepts p w=accepts p v ∧ jump p w=jump p v ∧ move p w=move p v := by
  let w := Window.mk v.data n
  have e : w.width=v.width := measured h a
  obtain ⟨b,d,_,t,_⟩ := padding p v h a
  have r : relay p w=relay p v := by rw [relay,show report p w=_ from d,show bit p w=_ from b];rfl
  have f : cut p w=cut p v := by rw [cut,e,r];rfl
  have g : accepts p w=accepts p v := by rw [accepts,e,f];rfl
  have j : jump p w=jump p v := by rw [jump,g,e,r,show travel p w=_ from t];rfl
  refine ⟨g,j,?_⟩
  change move p w=_
  rw [move,e,j];rfl

theorem detected (h : Holds p c u) (a : Synced (post u)) :
    let w := setBit p u (!signal p u)
    accepts p w=true ↔ output p u<cut p w := by
  let w := setBit p u (!signal p u)
  have b := h.recovered (signal p u)
  rw [unchanged] at b
  obtain ⟨e,_,f,g,_⟩ := h.flip
  have j : w.width=(post u).width := e
  rw [b.2.1] at f g
  obtain ⟨q,l⟩ := a
  change accepts p w=true ↔ output p u<cut p w
  rw [accepts,decide_eq_true_iff,j]
  constructor
  · intro s
    apply Classical.byContradiction
    intro y
    have r := h.inside.2
    have i := s.2 ⟨(-output p u).toNat,by omega⟩
    dsimp only at i
    rw [show -↑(-output p u).toNat=output p u by omega,←l] at i
    change w.data _=_ at f
    rw [f] at i
    exact (show ∀ b : Bool, (!b)≠b by decide) _ i
  intro y
  refine ⟨q,?_⟩
  intro i
  have m := i.isLt
  rw [←l]
  exact g _ (by omega)

theorem persist (h : Holds p c u) (b : Bool) (n : Nat) :
    let v := setBit p u b
    let r := move p v
    let a := state p r n
    let t := jump p v+elapsed p r n
    n<t ∧ a.data=frame v.data t ∧
      read p a=source p (update p c b) n ∧
      (alarm p (post a)=true ↔ Two.stopped p (source p (update p c b) n)) ∧
      0<cost p a ∧ elapsed p r n+cost p a=elapsed p r (n+1) := by
  obtain ⟨a,_,_,_,s,_⟩ := h.select b
  have l := positive p _ a
  have g := advanced p _ a
  rw [s] at g
  obtain ⟨d,e,j⟩ := trajectory g n
  refine ⟨by omega,?_,d.readout,d.step.2.2.1,schedule g n⟩
  rw [e,add]
  rfl

theorem switch (p : Program k) (c : State k) (n : Nat) :
    let u := state p (initial p c) n
    let d := source p c n
    let v := post u
    let w := setBit p u (!signal p u)
    let j := port p v
    v.data=frame ((code p).row (input c)) (elapsed p (initial p c) n+1) ∧
      w.data j=(!v.data j) ∧ (∀ i, i≠j → w.data i=v.data i) ∧
      report p v=d ∧ report p w=d ∧
      (relay p w≠relay p v ↔ distinct p d) ∧
      (accepts p w=true ↔ output p u<cut p w) ∧
      (∀ b m, let z := setBit p u b
              let r := move p z
              let a := state p r m
              let t := jump p z+elapsed p r m
              m<t ∧ a.data=frame z.data t ∧
                read p a=source p (update p d b) m ∧
                (alarm p (post a)=true ↔ Two.stopped p (source p (update p d b) m))) := by
  have h := (trajectory (installed p c) n).1
  obtain ⟨_,_,e,f,q,r,_,_,d,_⟩ := h.flip
  have y := stays (installed p c) (mounted p c) n
  refine ⟨(loop p c n).1,e,f,q,r,d,detected h y,?_⟩
  intro b m
  obtain ⟨a,g,v,j,_⟩ := persist h b m
  exact ⟨a,g,v,j⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast
