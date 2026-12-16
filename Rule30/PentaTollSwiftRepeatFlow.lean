import Rule30.PentaTollSwiftRepeatCone
import Rule30.PentaTollSwiftSender

/-! Labelled correctness of the single-site assisted film. The
register and alarm are computed by the actual physical slots. -/
namespace Rule30.Penta.Toll.Swift.Port
set_option Elab.async false
set_option maxHeartbeats 3500000

variable {Q : Type} (u : Sender Q) (d : Nat) (v : Nat → Bool) (f : Stream)

def flow : Flow Q :=
  ⟨u.p,u.s,3,u.label,u.output,listen u.program v d f,lamps f,
    carry u.program (listen u.program v d f),report u.program d v f⟩

theorem delta (j : Nat) :
    Pitch.shift u.p ((flow u d v f).phase j) ((flow u d v f).inlet j)=
      (flow u d v f).phase (j+1) := by
  simp only [Flow.inlet,Eye.names,flow,carry,Sender.program,Rule.next]
  cases listen u.program v d f j <;> rfl

theorem mark (j : Nat) :
    Pitch.alarm u.p ((flow u d v f).phase j) ((flow u d v f).inlet j)=
      (flow u d v f).report j := by
  simp only [Flow.inlet,Eye.names,flow,report,state,hit,Sender.program,sign,Pitch.alarm]
  cases listen u.program v d f j <;> simp

theorem gave (j : Nat) :
    (flow u d v f).gave (3*j) 3=
      let r := panel u.p (u.label j)
      Pitch.strip [lit r.a (lamps f (3*j)),lit r.b (lamps f (3*j+1)),
        lit r.c (lamps f (3*j+2))] := by
  have r : (3*j+1+1)/3=j := by omega
  have t : (3*j+1+1)%3=2 := by omega
  simp only [Flow.gave,flow,Eye.record,Pitch.slide,Eye.names,Sender.output,r,t,
    show 3*j/3=j by omega,show 3*j%3=0 by omega,show (3*j+1)/3=j by omega,
    show (3*j+1)%3=1 by omega]
  rfl

variable {u d v f}

theorem consistent (h : Runs u.program d v f) : (flow u d v f).Consistent := by
  refine ⟨rfl,delta u d v f,?_,mark u d v f⟩
  intro j
  have b := h.output j
  simp only [Kind.bits,List.cons.injEq,and_true,Sender.program,rule] at b
  change (flow u d v f).gave (3*j) 3=_
  rw [gave,b.1,b.2.1,b.2.2]
  exact outputs u.p (u.label j) (carry u.program (listen u.program v d f) j) (listen u.program v d f j)

theorem trace (h : Runs u.program d v f) (o : (flow u d v f).Ordered) :
    (∃t,plate.fires (film u.program d v f t)) ↔ ∃k,Triad.output u.p u.s k=true := by
  refine Iff.trans ?_ (o.accepted (consistent (u:=u) h))
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨j,_,r⟩ := (h.fires t).mp a
    exact ⟨j,r⟩
  rintro ⟨j,r⟩
  exact ⟨_,(h.fires _).mpr ⟨j,rfl,r⟩⟩

theorem repeated (h : Runs u.program d v f) (o : (flow u d v f).Ordered) :
    (∀n,∃t,n≤t ∧ plate.fires (film u.program d v f t)) ↔ ∃k,Triad.output u.p u.s k=true := by
  constructor
  · intro e
    obtain ⟨t,_,b⟩ := e 0
    exact (trace h o).mp ⟨t,b⟩
  intro a n
  obtain ⟨j,l,r⟩ := (o.repeated (consistent (u:=u) h)).mpr a n
  exact ⟨length*j+11235,by unfold length;omega,(h.fires _).mpr ⟨j,rfl,r⟩⟩

end Rule30.Penta.Toll.Swift.Port
