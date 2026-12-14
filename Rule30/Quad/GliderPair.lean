import Rule30.Quad.GliderLogic
import Rule30.Quad.GliderSeam

/-! An operation on two independently supplied records. We measure
sites from the upper boundary of the command field. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

structure Event (x : Row) (j : Int) (q p d : Bool) : Prop where
  ready : Has x (j-span d) (span d) (stage p d 0)
  control : x (j-1)=(!p)
  datum : x (j-256)=(!d)
  changed : frame x 1 (j-1)=(p ^^ q)
  copied : frame x 2 (j-3)=(p ^^ q)
  flag : frame x 5 (j-2)=(q && p)
  held : ∀ t≤197,Has (frame x t) (j-span d) (size d) (stage false d t)
  seam : Has (frame x 199) (j-258) 13 (window q p d)

variable {x : Row} {j : Int} {q p d : Bool}

private def source (p d q : Bool) (t : Nat) :=
  if q then evolve (join 1 (span d) (raw p d) token) t else stage p d t

private theorem early (p d q : Bool) :
    (source p d q 1).testBit (size d+254)=(p ^^ q) ∧
    (source p d q 2).testBit (size d+252)=(p ^^ q) ∧
    (source p d q 5).testBit (size d+253)=(q && p) := by
  decide +revert +kernel

private theorem first (h : Has x j (span d) (stage p d 0)) (k : Port x (j+span d) q)
    (t : Nat) (ht : t≤5) : Has (frame x t) j (span d) (source p d q t) := by
  cases q with
  | false => exact still h k t
  | true => exact after ((initial h).append k) t (by omega)

theorem operate (h : Has x (j-span d) (span d) (stage p d 0)) (k : Port x j q) :
    Clear x (j-span d) (phase d) (duration d) ∧ Event x j q p d ∧
    Port (frame x (duration d)) (j-span d) q := by
  have m : Port x (j-span d+span d) q := by rwa [Int.sub_add_cancel]
  obtain ⟨a,b,e⟩ := cross h m
  obtain ⟨c,f⟩ := stored h
  rw [show j-span d+size d=j-255 by unfold span;omega,
    show j-255+254=j-1 by omega] at c
  rw [show j-span d+size d-1=j-256 by unfold span;omega] at f
  have s := cut b
  rw [show j-span d+size d-3=j-258 by unfold span;omega] at s
  refine ⟨a,⟨h,c,f,?_,?_,?_,untouched h m,s⟩,e⟩
  · rw [show j-1=j-span d+↑(size d+254:Nat) by unfold span;omega]
    exact (first h m 1 (by decide) _ (by unfold span;omega)).symm.trans (early p d q).1
  · rw [show j-3=j-span d+↑(size d+252:Nat) by unfold span;omega]
    exact (first h m 2 (by decide) _ (by unfold span;omega)).symm.trans (early p d q).2.1
  rw [show j-2=j-span d+↑(size d+253:Nat) by unfold span;omega]
  exact (first h m 5 (by decide) _ (by unfold span;omega)).symm.trans (early p d q).2.2

theorem Event.logic (r : Event x j q p d) : Logic (frame x 199) (j-258) q p d :=
  Transfer.logic r.seam

theorem Event.transfer (r : Event x j q p d) :
    frame x 199 (j-248)=(p ^^ q) ∧ frame x 201 (j-252)=(!(p && q)) ∧
    frame x 203 (j-254)=(!(p && q)) ∧ frame x 204 (j-256)=output q p d ∧
    frame x 205 (j-258)=(!(d || output q p d)) := by
  have z := r.logic
  have a := z.decision
  have b := z.arrived
  have c := z.target
  have e := z.used
  rw [←add] at a b c e
  rw [show j-248=j-258+10 by omega,show j-252=j-258+6 by omega,
    show j-254=j-258+4 by omega,show j-256=j-258+2 by omega]
  exact ⟨z.written,a,b,c,e⟩

end Rule30.Quad.Glider.Transfer
