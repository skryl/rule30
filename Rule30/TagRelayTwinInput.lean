import Rule30.TagRelayTwinRun

/-! An infinite western continuation is shared by the four literal
assignments, with ultimately periodic exteriors. The detectors stay
fixed as the two gaps vary. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Fir (view)
open Birch (Returns Exterior)

theorem exterior (r s : Nat) :
    ∃n d,0<d ∧ Exterior (Pins.face (west r s) false false) n d := by
  let x := board r s false false
  have z : Returns (view x (-1)) (78+period*done r s) (period*5) := by
    intro j l
    rw [Fir.view_run,Fir.view_run,view,view,Nat.add_assoc,←Nat.mul_add,run_add,run_add _ 78]
    have g : Loaded (run x 78) r s false false := installed r s false false
    have h := (g.turn (done r s+5)).base (-1+j) (by omega)
    rw [(cyclic r s).same] at h
    exact h.trans ((g.turn (done r s)).base _ (by omega)).symm
  obtain ⟨n,d,l,_,h⟩ := z.exterior (by decide)
  refine ⟨n+1,d,l,fun k => ?_⟩
  have e := h k
  rwa [view,view,show (-1:Int)+(-1-↑(n+k+d))= -1-↑(n+1+k+d) by omega,
    show (-1:Int)+(-1-↑(n+k))= -1-↑(n+1+k) by omega] at e

theorem literal (r s : Nat) :
    ∃e : Encoding,e.right=Serial.east ∧ ∀a b,e.row (seed r s a b)=board r s a b := by
  obtain ⟨n,d,l,h⟩ := exterior r s
  refine ⟨Pins.pack (west r s) n d l,rfl,fun a b => ?_⟩
  obtain ⟨_,_,p,q⟩ := Prefix.parse r s a b
  rw [Pins.installed l h,p,q]
  rfl

theorem common (r s : Nat) (a b c d : Bool) (j : Int) :
    board r s a b j≠board r s c d j ↔ (j=36 ∧ a≠c) ∨ (j=38 ∧ b≠d) :=
  Pins.common _ _ _ _ _ _

theorem family (r s : Nat) :
    ∃e : Encoding,e.right=Serial.east ∧ ∀a b,
      let x := e.row (seed r s a b)
      x=board r s a b ∧ x 36=a ∧ x 38=b ∧
      ((alarm true).eventually x ↔ a=b) ∧ ((alarm false).eventually x ↔ alert a b=true) ∧
      ∀u,(simulation u).Rel (beginAt r s a b) x ∧ ∀t,
        ((alarm u).fires (run x t) ↔ signal r s a b u t) ∧
        (heard u x t ↔ signal r s a b u t) := by
  obtain ⟨e,h,w⟩ := literal r s
  refine ⟨e,h,?_⟩
  intro a b
  rw [w]
  have q := installed r s a b
  exact ⟨rfl,(Pins.literal _ _ _).1,(Pins.literal _ _ _).2,q.both.2.trans (halts _ _ _ _),
    q.both.1.trans (source_iff _ _ _ _),fun u => ⟨q.init u,fun t => ⟨q.spatial u t,q.temporal u t⟩⟩⟩

end Rule30.TagRelay.Veto.Twin
