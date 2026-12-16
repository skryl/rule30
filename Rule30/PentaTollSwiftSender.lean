import Rule30.PentaTollSwiftCycle

/-! The three western taps have different labels. All labels
and headers are static. The phase and incoming bit are live. -/
namespace Rule30.Penta.Toll.Swift
open Triad (Token)
set_option Elab.async false
variable {Q : Type}

structure Sender (Q : Type) where
  p : Counter.Program Q
  s : Two.Config Q
  label : Nat → Token Q
  admit : Nat → Bool

def offset (i : Nat) := if i=0 then 5 else if i=1 then 8 else 69545
def voice (x : Row) (k : Nat) :=
  run x (length*(k/3)+offset (k%3)) (-1)

namespace Sender
variable (u : Sender Q) (x : Row)

def program : Program := fun j => {rule u.p (u.label j) with admit := u.admit (j+1)}
def output (k : Nat) := (panel u.p (u.label (k/3))).atIndex (k%3)

def flow : Flow Q :=
  ⟨u.p,u.s,3,u.label,u.output,receive u.program x,voice x,carry u.program (receive u.program x),mark x u.program⟩

theorem delta (j : Nat) :
    Pitch.shift u.p ((u.flow x).phase j) ((u.flow x).inlet j)=(u.flow x).phase (j+1) := by
  simp only [Flow.inlet,Eye.names,flow,carry,program,Rule.next]
  cases receive u.program x j <;> rfl

theorem report (j : Nat) :
    Pitch.alarm u.p ((u.flow x).phase j) ((u.flow x).inlet j)=mark x u.program j := by
  simp only [Flow.inlet,Eye.names,flow,mark,program,sign,Pitch.alarm]
  cases receive u.program x j <;> simp

theorem word (j : Nat) :
    (u.flow x).gave (3*j) 3=
      let v := panel u.p (u.label j)
      Pitch.strip [lit v.a (run x (length*j+5) (-1)),
        lit v.b (run x (length*j+8) (-1)),lit v.c (run x (length*j+69545) (-1))] := by
  have r : (3*j+1+1)/3=j := by omega
  have t : (3*j+1+1)%3=2 := by omega
  simp only [Flow.gave,flow,Eye.record,Pitch.slide,Eye.names,output,voice,r,t,
    show 3*j/3=j by omega,show 3*j%3=0 by omega,show (3*j+1)/3=j by omega,
    show (3*j+1)%3=1 by omega]
  rfl

variable {x}

theorem wrote (e : Fits x u.program) (j : Nat) :
    (u.flow x).gave (3*j) 3=Pitch.emit u.p ((u.flow x).phase j) ((u.flow x).inlet j) := by
  have b := (e.effect j).output
  simp only [lights,Kind.bits,←run_add,List.cons.injEq,and_true,program,rule] at b
  rw [word,b.1,b.2.1,b.2.2]
  exact outputs u.p (u.label j) (carry u.program (receive u.program x) j) (receive u.program x j)

theorem consistent (e : Fits x u.program) : (u.flow x).Consistent :=
  ⟨rfl,u.delta x,u.wrote e,u.report x⟩

theorem alarm (e : Fits x u.program) (o : (u.flow x).Ordered) :
    plate.eventually x ↔ ∃k,Triad.output u.p u.s k=true := by
  refine Iff.trans ?_ (o.accepted (u.consistent e))
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,_,b⟩ := (e.fires t).mp h
    exact ⟨j,b⟩
  rintro ⟨j,b⟩
  exact ⟨_,(e.fires _).mpr ⟨j,rfl,b⟩⟩

theorem repeated (e : Fits x u.program) (o : (u.flow x).Ordered) :
    (∀n,∃t,n≤t ∧ sparse (run x) t) ↔ ∃k,Triad.output u.p u.s k=true := by
  constructor
  · intro h
    obtain ⟨t,_,b⟩ := h 0
    exact (u.alarm e o).mp ⟨t,((e.every t).1).mp b⟩
  intro h n
  obtain ⟨j,l,a⟩ := (o.repeated (u.consistent e)).mpr h n
  exact ⟨length*j+11235,by unfold length;omega,((e.every _).1).mpr ((e.fires _).mpr ⟨j,rfl,a⟩)⟩

end Sender
end Rule30.Penta.Toll.Swift
