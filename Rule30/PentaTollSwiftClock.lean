import Rule30.PentaTollSwiftReentry

/-! A frame at slot j lasts D+8j slots, so its successor starts
at D+9j. A complete frame transcribes one Triad pass, including
its report bit. Internal phases need not be cold. -/
namespace Rule30.Penta.Toll.Swift.Nine
open Triad (Token Word beginAt)
set_option Elab.async false
variable {Q : Type} {c : Code (Token Q)} {u : Sender Q}
variable {x : Row} {d j : Nat} {q r b : Bool} {w y : Word Q}

structure Frame (c : Code (Token Q)) (u : Sender Q) (x : Row) (d j : Nat)
    (q : Bool) (w : Word Q) : Prop where
  aligned : ∃i,j=c.period*i
  low : receive u.program x j=false
  phase : carry u.program (receive u.program x) j=q
  word : Eye.record c.address (receive u.program x) j (d+8*j)=w

namespace Mounted
variable (h : Mounted c u x d)

theorem initial (a : Eye.record c.address (receive u.program x) 0 d=w) :
    Frame c u x d 0 false w := by
  refine ⟨⟨0,by rw [Nat.mul_zero]⟩,by simp [receive,contacts],rfl,?_⟩
  rwa [Nat.mul_zero,Nat.add_zero]

include h

theorem turn (m : Frame c u x d j q w) (g : Triad.read u.p q w=⟨r,y,b⟩) :
    Frame c u x d (d+9*j) r y ∧
      (b=true ↔ ∃i,j≤i ∧ i<d+9*j ∧ mark x u.program i=true) := by
  have f := (u.consistent h.ready).sweep j (d+8*j)
  have got : (u.flow x).got j (d+8*j)=w := by
    change Eye.record u.label (receive u.program x) _ _=_
    rw [h.naming,m.word]
  have v : (u.flow x).phase j=q := m.phase
  have z : (u.flow x).p=u.p := rfl
  rw [v,got,z,g,show j+(d+8*j)=d+9*j by omega] at f
  obtain ⟨a,l,t⟩ := f
  refine ⟨⟨?_,h.channel.silent (admittedHigh h.ready) m.low,a.symm,?_⟩,?_⟩
  · obtain ⟨n,p⟩ := h.channel.aligned
    obtain ⟨i,e⟩ := m.aligned
    exact ⟨n+i*9,by rw [Nat.mul_add,←Nat.mul_assoc,←p,←e];omega⟩
  · change y=Eye.record u.output (voice x) (3*j) (3*(d+8*j)) at l
    rw [h.taps] at l
    rw [l,←h.channel.transcript,show 3*(3*j)=9*j by omega,
      show 3*(3*(d+8*j))=d+8*(d+9*j) by omega]
  rw [Flow.hears,show j+(d+8*j)=d+9*j by omega] at t
  exact t

theorem pass (m : Frame c u x d j q w) (g : Triad.Pass u.p q w r y) :
    Frame c u x d (d+9*j) r y ∧
      ∀i,j≤i → i<d+9*j → mark x u.program i=false := by
  obtain ⟨v,t⟩ := h.turn (b:=false) m g
  exact ⟨v,fun i a l => Bool.eq_false_iff.mpr (fun f => Bool.false_ne_true (t.mpr ⟨i,a,l,f⟩))⟩

theorem reentry (m : Frame c u x d j false w) :
    Mounted c u (scene x j) (d+8*j) ∧
      Eye.record c.address (receive u.program (scene x j)) 0 (d+8*j)=w :=
  ⟨h.shift m.aligned m.phase m.low,(shiftedInput h.periodic m.aligned m.low _).trans m.word⟩

end Mounted
end Rule30.Penta.Toll.Swift.Nine
