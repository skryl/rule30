import Rule30.ForwardLoomB75QuartetHistory

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Strike (alarm)
open TrackChime (fourPulses lock locked adjacent)

variable {u : Wire} {x : Row} {t a b : Nat}

theorem pair : adjacent u a b ↔ recent u b a ∧ u b := by
  constructor
  · rintro ⟨p,q,r,s⟩
    exact ⟨⟨p,q,s⟩,r⟩
  rintro ⟨⟨p,q,s⟩,r⟩
  exact ⟨p,q,r,s⟩

theorem four (u : Wire) (t : Nat) :
    full u t ↔ ∃a b c,fourPulses u a b c t ∧ lock a b c t := by
  constructor
  · rintro ⟨p,h,c,r,z,b,s,w,a,v,y⟩
    exact ⟨a,b,c,⟨pair.mpr ⟨v,s.1⟩,pair.mpr ⟨s,r.1⟩,pair.mpr ⟨r,p⟩⟩,y,w,z,h⟩
  rintro ⟨a,b,c,⟨e,f,g⟩,p,q,r,s⟩
  exact ⟨(pair.mp g).2,s,c,(pair.mp g).1,r,b,(pair.mp f).1,q,a,(pair.mp e).1,p⟩

theorem response (h : Grid u) (g : Base x 0 0) (t : Nat) :
    alarm.fires (drive x u t) ↔
      ∃a b c d,t=d+978 ∧ fourPulses u a b c d ∧ lock a b c d := by
  rw [allTicks h g]
  constructor
  · rintro ⟨k,rfl,e⟩
    obtain ⟨a,b,c,f⟩ := (four _ _).mp ((exactReport h k).mp e)
    exact ⟨a,b,c,_,rfl,f⟩
  rintro ⟨a,b,c,d,rfl,e⟩
  obtain ⟨k,rfl⟩ := h d e.1.2.2.2.2.1
  exact ⟨k,rfl,(exactReport h k).mpr ((four _ _).mpr ⟨a,b,c,e⟩)⟩

theorem triggered (h : Grid u) (g : Base x 0 0) :
    (∃t,alarm.fires (drive x u t)) ↔ locked u := by
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨a,b,c,d,_,q⟩ := (response h g t).mp e
    exact ⟨a,b,c,d,q⟩
  rintro ⟨a,b,c,d,q⟩
  exact ⟨d+978,(response h g _).mpr ⟨a,b,c,d,rfl,q⟩⟩

theorem receiver : ∃e : Encoding,∀u,Grid u → ∀t,
    alarm.fires (drive (e.row []) u t) ↔
      ∃a b c d,t=d+978 ∧ fourPulses u a b c d ∧ lock a b c d := by
  obtain ⟨e,g⟩ := stationary
  exact ⟨e,fun _ h => response h g⟩

end Rule30.ForwardLoom.B75.Quartet
