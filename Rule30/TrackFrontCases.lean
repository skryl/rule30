import Rule30.TrackFrontSeal

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Once commitment occurs, it remains visible in every
future of the same row. This makes it possible to classify
the original detector from a later physical contact. -/

open Coupler.Wicket (Gate Ready Low fire)

def Terminal (x : Row) (q a : Int) :=
  16≤mark x q a ∨ Seal x a ∨ Gate x a

variable {x : Row} {q a b i : Int} {T : Nat}

theorem persist (T : Nat) :
    Fired x q ↔ Fired (run x T) (q+39*↑T) := by
  constructor
  · rintro ⟨t,c,v,w⟩
    obtain ⟨d,y,z,_⟩ := irrevocable v w T
    refine ⟨t,d,?_⟩
    rw [←run_add,Nat.add_comm T t,show q+39*↑T+39*↑t=q+39*↑t+39*↑T by omega,run_add]
    exact ⟨y,z⟩
  rintro ⟨t,c,v,w⟩
  refine ⟨T+t,c,?_⟩
  rw [run_add,show q+39*↑(T+t:Nat)=q+39*↑T+39*↑t by omega]
  exact ⟨v,w⟩

theorem later (h : Spot x q a) (s : i+14≤a)
    (g : Spot (run x T) (q+39*↑T) b) :
    Reports x i ↔ Reports (run x T) (b-14) := by
  rw [receiver h s,receiver g (by omega),persist T]

theorem gateAlarm (h : Gate x a) (l : i+14≤a) :
    Reports x i ↔ fire x a ∨ ∃k,Low (run x 11) a k := by
  by_cases f : fire x a
  · obtain ⟨u,m⟩ := Coupler.Wicket.commit h f (q:=2-a+39) (by omega)
    have r : Fired x (2-a) := by
      refine ⟨1,a+2,?_⟩
      rw [show 2-a+39*↑(1:Nat)=2-a+39 by omega]
      exact ⟨u,by change 16≤mark (step x) _ _;omega⟩
    exact iff_of_true ((receiver (Coupler.Wicket.spot h) l).mpr r) (.inl f)
  have v : Ready (run x 11) a := Coupler.Wicket.cycle h f
  rw [or_iff_right f,←Coupler.Wicket.occurs v l,receiver (Coupler.Wicket.spot h) l,
    receiver (Coupler.Wicket.spot v.1) l,persist 11]
  have e := Coupler.Wicket.spot v.1
  have d : Spot (run x 11) (2-a+39*↑(11:Nat)) a := by
    refine ⟨e.1.phase (by omega),?_⟩
    rw [same (j:=2-a+a) (by omega)];exact e.2
  rw [←receiver d l,←receiver e l]

theorem resolve (h : Spot x q a) (s : i+14≤a)
    (g : Spot (run x T) (q+39*↑T) b) (v : Terminal (run x T) (q+39*↑T) b) :
    Reports x i ∨ ¬Reports x i ∧ Seal (run x T) b ∨
      Gate (run x T) b ∧ (Reports x i ↔
        fire (run x T) b ∨ ∃k,Low (run x (T+11)) b k) := by
  rcases v with u|u|u
  · exact .inl ((receiver h s).mpr ⟨T,b,g,u⟩)
  · exact .inr (.inl ⟨fun r => u.silent (i:=b-14) (by omega) ((later h s g).mp r),u⟩)
  right;right
  refine ⟨u,?_⟩
  rw [later h s g,gateAlarm u (by omega),run_add]

end Rule30.TrackFront
