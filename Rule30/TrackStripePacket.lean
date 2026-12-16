import Rule30.TrackStripeCount

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def Send (u : Word) (a T : Nat) (x : Message) :=
  ∃d,EndAt u a d ∧ T=a+delay d+((origin u a-↑(delay d))-edge u).toNat ∧
    (x.high=true ↔ phase u a d=0) ∧ (x.fresh=true ↔ ¬Known u a d)

theorem receipt {u : Word} (h : u≠[]) (a T : Nat) (x : Message) (l : 0<a) :
    Send u a T x ↔ T=2*a ∧ (x.high=true ↔ level a%3=0) ∧
      (x.fresh=true ↔ ∃i,a=2^i) := by
  have g := scan h a l
  have d := (distance u a _ (cutoff u a l)).2
  have y := count h _ (TrackSeed.boundAge l)
  constructor
  · rintro ⟨n,v,p,w,z⟩
    have := First.unique v g
    subst n
    exact ⟨p.trans d,by rw [←y];exact w,z.trans (fresh h l)⟩
  rintro ⟨e,b,f⟩
  exact ⟨_,g,e.trans d.symm,by rw [y];exact b,f.trans (fresh h l).symm⟩

def Channel (u : Word) (p : Wire) := ∀a,0<a → Send u a (2*a) (p a)

theorem existsChannel {u : Word} (h : u≠[]) : ∃p,Channel u p := by
  classical
  refine ⟨fun a => ⟨decide (level a%3=0),decide (∃i,a=2^i)⟩,?_⟩
  intro t l
  exact (receipt h _ _ _ l).mpr ⟨rfl,decide_eq_true_iff,decide_eq_true_iff⟩

theorem view {u : Word} (h : u≠[]) {p : Wire} (c : Channel u p) :
    (fun t => p (epoch u+t))=TrackCable.code u := by
  funext t
  have x := ((receipt h _ _ _ (TrackRay.age u t)).mp (c _ (TrackRay.age u t))).2
  have y : (p (epoch u+t)).high=(TrackCable.code u t).high :=
    Bool.eq_iff_iff.mpr (x.1.trans (TrackCable.grade h (t:=t) (j:=level (epoch u+t)) rfl).symm)
  have z : (p (epoch u+t)).fresh=(TrackCable.code u t).fresh :=
    Bool.eq_iff_iff.mpr (x.2.trans ((TrackCable.pulse h).trans (exactRecord h)).symm)
  exact (show ∀a b : Message,a.high=b.high → a.fresh=b.fresh → a=b by
    intro a b;cases a;cases b;simp;exact And.intro) _ _ y z

end Rule30.TrackStripe
