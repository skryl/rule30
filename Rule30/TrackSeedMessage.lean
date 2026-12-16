import Rule30.TrackSeedCount

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

def date (u : Word) (a : Nat) := pad u+2*a

def Send (u : Word) (a T : Nat) (x : Message) :=
  ∃d,EndAt u a d ∧ T=a+d/2+(pad u+a-d/2) ∧
    (x.high=true ↔ phase u a d=0) ∧ (x.fresh=true ↔ ¬Known u a d)

theorem receipt (u : Word) (a T : Nat) (x : Message) (l : 0<a) :
    Send u a T x ↔ T=date u a ∧ (x.high=true ↔ level a%3=0) ∧
      (x.fresh=true ↔ ∃i,a=2^i) := by
  have g := exact u a l
  have d := cutoff u a l
  have y := count (u:=u) _ (boundAge l)
  constructor
  · rintro ⟨n,v,p,w,z⟩
    have := First.unique v g
    subst n
    exact ⟨by unfold date;omega,by rw [←y];exact w,z.trans (fresh l)⟩
  rintro ⟨e,b,f⟩
  exact ⟨_,g,by unfold date at e;omega,by rw [y];exact b,f.trans (fresh l).symm⟩

def Channel (u : Word) (p : Wire) := ∀a,0<a → Send u a (date u a) (p a)

theorem existsChannel (u : Word) : ∃p,Channel u p := by
  classical
  refine ⟨fun a => ⟨decide (level a%3=0),decide (∃i,a=2^i)⟩,?_⟩
  intro t l
  exact (receipt _ _ _ _ l).mpr ⟨rfl,decide_eq_true_iff,decide_eq_true_iff⟩

theorem view {u : Word} (h : u≠[]) {p : Wire} (c : Channel u p) :
    (fun t => p (epoch u+t))=TrackCable.code u := by
  funext t
  have x := ((receipt _ _ _ _ (TrackRay.age u t)).mp (c _ (TrackRay.age u t))).2
  have y : (p (epoch u+t)).high=(TrackCable.code u t).high :=
    Bool.eq_iff_iff.mpr (x.1.trans (TrackCable.grade h (t:=t) (j:=level (epoch u+t)) rfl).symm)
  have z : (p (epoch u+t)).fresh=(TrackCable.code u t).fresh :=
    Bool.eq_iff_iff.mpr (x.2.trans ((TrackCable.pulse h).trans (exactRecord h)).symm)
  exact (show ∀a b : Message,a.high=b.high → a.fresh=b.fresh → a=b by
    intro a b;cases a;cases b;simp;exact And.intro) _ _ y z

end Rule30.TrackSeed
