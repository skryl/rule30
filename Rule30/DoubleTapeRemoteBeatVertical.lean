import Rule30.DoubleTapeRemoteBeatResult

/-! Eight consecutive samples at a single column suffice. This word
never occurs in any phase of the undisturbed stock. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


def sample (i : Fin 8) := (53:Nat).testBit i.val
def matchAt (z : Row) (t : Nat) := 7≤t ∧ ∀ i : Fin 8, run z (t-7+i.val) 0=sample i

private theorem unique (a : Fin 101) :
    ¬∀ i : Fin 8, bit (↑a.val+10*↑i.val)=sample i := by
  decide +revert +kernel

variable {z : Row} {p : Int} {n t : Nat} {q : Bool}

theorem silent (s : ∀ i : Fin 8,run z (t-7+i.val) 0=bit (p+10*↑i.val)) :
    ¬matchAt z t := by
  intro m
  apply unique ⟨(p%101).toNat,by omega⟩
  intro i
  rw [←m.2 i,s]
  apply bit.same
  dsimp
  omega

theorem Observation.absent (e : Observation z p n q) (h : q=false → t<n-18) :
    ¬matchAt z t := by
  intro a
  have w := a.1
  apply silent (p:=p+10*↑(t-7:Nat)) _ a
  intro i
  have r := e.beat (t-7+i.val) (fun g => by have := h g;omega)
  rw [←show p+10*↑(t-7+i.val:Nat)=p+10*↑(t-7:Nat)+10*↑i.val by omega]
  exact Classical.byContradiction fun k =>
    let b := r.mp k
    absurd b.1 (by have := h b.2;omega)

theorem Observation.hear (e : Observation z (phaseAt T m) (date T m) false) :
    matchAt z (date T m-18) := by
  refine ⟨by unfold date;omega,?_⟩
  intro i
  have u : date T m-18-7+i.val≤date T m-18 := by unfold date;omega
  have r := e.beat _ (fun _ => u)
  have a : bit (phaseAt T m+10*↑(date T m-18-7+i.val:Nat))=
      bit (95+10*(16+(i.val:Int))) := by
    apply bit.same
    unfold phaseAt site origin date
    omega
  rw [a] at r
  have d (k : Fin 8) (c : Bool) :
      (c≠bit (95+10*(16+(k.val:Int))) ↔ k.val=7 ∧ false=false) → c=sample k := by
    decide +revert +kernel
  exact d i _ (by rwa [show date T m-18-7+i.val=date T m-18 ↔ i.val=7 by unfold date;omega] at r)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
