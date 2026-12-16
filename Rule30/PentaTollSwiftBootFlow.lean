import Rule30.PentaTollSwiftBootWatch
import Rule30.PentaTollSwiftSender

/-! Both types of load give the same logical sender. Prescribed
groups can thus execute the first queue cycle autonomously. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
set_option Elab.async false

theorem active {s : Menu} {x : Row} {p : Program} (e : Fits x p s)
    (k : Nat) (h : voice x k=true) : receive p s x (k/3)=true := by
  cases b : receive p s x (k/3) with
  | true => rfl
  | false =>
    have dark (m : Kind) (q : Bool) : m.bits (q,false)=[false,false,false] := by
      cases m <;> cases q <;> decide
    have d := (e.effect (k/3)).output
    have w : (p (k/3)).admit (pair x p s (k/3))=
        (carry (control p) (receive p s x) (k/3),receive p s x (k/3)) := rfl
    rw [w,b,dark] at d
    simp only [lights,←run_add,List.cons.injEq,and_true] at d
    rw [voice,offset] at h
    split at h
    · rw [d.1] at h;contradiction
    split at h
    · rw [d.2.1] at h;contradiction
    rw [d.2.2] at h;contradiction

variable {Q : Type} (u : Sender Q) (s : Menu) (x : Row)

def flow : Flow Q :=
  ⟨u.p,u.s,3,u.label,u.output,receive (plan u) s x,voice x,
    carry u.program (receive (plan u) s x),mark x (plan u) s⟩

theorem delta (j : Nat) :
    Pitch.shift u.p ((flow u s x).phase j) ((flow u s x).inlet j)=(flow u s x).phase (j+1) := by
  simp only [Flow.inlet,Eye.names,flow,carry,Sender.program,Rule.next]
  cases receive (plan u) s x j <;> rfl

theorem report (j : Nat) :
    Pitch.alarm u.p ((flow u s x).phase j) ((flow u s x).inlet j)=mark x (plan u) s j := by
  have e : mark x (plan u) s j=((u.program j).act==.stop && receive (plan u) s x j &&
      !carry u.program (receive (plan u) s x) j) := rfl
  rw [e]
  simp only [Flow.inlet,Eye.names,flow,Sender.program,sign,Pitch.alarm]
  cases receive (plan u) s x j <;> simp

theorem word (j : Nat) :
    (flow u s x).gave (3*j) 3=
      let v := panel u.p (u.label j)
      Pitch.strip [lit v.a (run x (length*j+5) (-1)),
        lit v.b (run x (length*j+8) (-1)),lit v.c (run x (length*j+69545) (-1))] := by
  have r : (3*j+1+1)/3=j := by omega
  have t : (3*j+1+1)%3=2 := by omega
  simp only [Flow.gave,flow,Eye.record,Pitch.slide,Eye.names,Sender.output,voice,r,t,
    show 3*j/3=j by omega,show 3*j%3=0 by omega,show (3*j+1)/3=j by omega,
    show (3*j+1)%3=1 by omega]
  rfl

variable {x}

theorem wrote (e : Fits x (plan u) s) (j : Nat) :
    (flow u s x).gave (3*j) 3=Pitch.emit u.p ((flow u s x).phase j) ((flow u s x).inlet j) := by
  have b := (e.effect j).output
  simp only [lights,Kind.bits,←run_add,List.cons.injEq,and_true,plan,Sender.program,rule] at b
  rw [word,b.1,b.2.1,b.2.2]
  exact outputs u.p (u.label j) (carry u.program (receive (plan u) s x) j) (receive (plan u) s x j)

theorem consistent (e : Fits x (plan u) s) : (flow u s x).Consistent :=
  ⟨rfl,delta u s x,wrote u s e,report u s x⟩

theorem alarm (e : Fits x (plan u) s) (o : (flow u s x).Ordered) :
    plate.eventually x ↔ ∃k,Triad.output u.p u.s k=true := by
  refine Iff.trans ?_ (o.accepted (consistent u s e))
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,_,b⟩ := (e.fires t).mp h
    exact ⟨j,b⟩
  rintro ⟨j,b⟩
  exact ⟨_,(e.fires _).mpr ⟨j,rfl,b⟩⟩

theorem repeated (e : Fits x (plan u) s) (o : (flow u s x).Ordered) :
    (∀n,∃t,n≤t ∧ sparse (run x) t) ↔ ∃k,Triad.output u.p u.s k=true := by
  constructor
  · intro h
    obtain ⟨t,_,b⟩ := h 0
    exact (alarm u s e o).mp ⟨t,((e.every t).1).mp b⟩
  intro h n
  obtain ⟨j,l,a⟩ := (o.repeated (consistent u s e)).mpr h n
  exact ⟨length*j+11235,by unfold length;omega,((e.every _).1).mpr ((e.fires _).mpr ⟨j,rfl,a⟩)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot
