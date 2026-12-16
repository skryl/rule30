import Rule30.PentaTollSwiftClock
import Rule30.TwoQuotient

/-! A physical instruction checkpoint. Every non-halting step uses
one or four passes. Halting freezes the source state and produces
a real detector event during the next pass. -/
namespace Rule30.Penta.Toll.Swift.Nine
open Triad (Token beginAt)
set_option Elab.async false
variable {Q : Type} {c : Code (Token Q)} {u : Sender Q}
variable {x : Row} {d : Nat} {s : Two.Config Q}

def Loaded (c : Code (Token Q)) (u : Sender Q) (s : Two.Config Q) (x : Row) (d : Nat) :=
  Mounted c u x d ∧ Eye.record c.address (receive u.program x) 0 d=beginAt s

namespace Loaded
variable (a : Loaded c u s x d)
include a

theorem order : ((restart u s).flow x).Ordered := a.1.order a.2

theorem step :
    ∃j,(j=d ∨ j=820*d) ∧ Frame c u x d j false (beginAt (Two.step u.p s)) ∧
      (Two.stopped u.p s ↔ ∃i,i<j ∧ mark x u.program i=true) := by
  have h := a.1
  have v := Mounted.initial (c:=c) (u:=u) a.2
  by_cases stop : Two.stopped u.p s
  · obtain ⟨m,t⟩ := h.turn v (Triad.forever stop)
    have e : Two.step u.p s=s := by rw [Two.step,show u.p s.pc=.halt from stop]
    rw [e]
    obtain ⟨i,_,l,f⟩ := t.mp rfl
    exact ⟨_,.inl (by omega),m,fun _ => ⟨i,l,f⟩,fun _ => stop⟩
  rcases Triad.instruction stop with z|⟨_,_,_,_,z,b,l,g⟩
  · obtain ⟨m,t⟩ := h.pass v z
    refine ⟨_,.inl (by omega),m,iff_of_false stop ?_⟩
    rintro ⟨i,w,f⟩
    rw [t _ (Nat.zero_le _) w] at f
    contradiction
  obtain ⟨m,t⟩ := h.pass v z
  obtain ⟨n,r⟩ := h.pass m b
  obtain ⟨o,p⟩ := h.pass n l
  obtain ⟨q,k⟩ := h.pass o g
  refine ⟨_,.inr (by omega),q,iff_of_false stop ?_⟩
  rintro ⟨i,w,f⟩
  have silent : mark x u.program i=false := by
    by_cases a1 : i<d
    · exact t _ (by omega) (by omega)
    by_cases a2 : i<10*d
    · exact r _ (by omega) (by omega)
    by_cases a3 : i<91*d
    · exact p _ (by omega) (by omega)
    exact k _ (by omega) w
  rw [silent] at f
  contradiction

theorem instruction :
    ∃j,(j=d ∨ j=820*d) ∧ Loaded c u (Two.step u.p s) (scene x j) (d+8*j) ∧
      (Two.stopped u.p s ↔ ∃t,t<length*j ∧ plate.fires (run x t)) := by
  obtain ⟨j,l,m,g⟩ := a.step
  have h := a.1
  refine ⟨j,l,h.reentry m,g.trans ?_⟩
  constructor
  · rintro ⟨i,b,f⟩
    exact ⟨length*i+11235,by unfold length;omega,(h.ready.fires _).mpr ⟨i,rfl,f⟩⟩
  rintro ⟨t,b,f⟩
  obtain ⟨i,e,w⟩ := (h.ready.fires _).mp f
  exact ⟨i,by unfold length at *;omega,w⟩

theorem state (m : Nat) :
    ∃j,m≤j ∧ Loaded c u (iterateSource (Two.step u.p) s m) (scene x j) (d+8*j) := by
  induction m with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    simpa only [scene,run,iterateSource,Nat.mul_zero,Nat.add_zero] using a
  | succ m ih =>
    obtain ⟨j,l,h⟩ := ih
    obtain ⟨i,b,f,_⟩ := h.instruction
    have p := h.1.channel.pos
    rw [Two.Quotient.compose]
    refine ⟨j+i,by omega,?_⟩
    rw [scene,Nat.mul_add,run_add,show d+8*(j+i)=d+8*j+8*i by omega]
    exact f

end Loaded
end Rule30.Penta.Toll.Swift.Nine
