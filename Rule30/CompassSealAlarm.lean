import Rule30.CompassSealEdges

/-!
One row predicate at all ordinary ticks. The only data test
after validity is one raw cell three sites beyond the right
front. There is no step counter or recurrence of release times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Beam (Front)
open Center (Edge)

variable {p : Target} {w u v : Word} {t : Nat}

theorem raw (h : check p 0 w u v=true) :
    let y := run (Bell.input p w) (date p w u v)
    y (right (date p w u v)+3)=true ↔ p.marked (state p u.length v) := by
  let s := initial p w
  let e := serial p u v
  let k := e-s
  have now : s+k=e := Nat.add_sub_of_le (reachable h)
  have site : right (date p w u v)+3=↑(32*k:Nat)+10 := by
    unfold right date k e s
    omega
  dsimp only
  rw [site]
  change Bell.atTime (Bell.input p w) (32*k)=true ↔ _
  rw [←Bell.physical,board,HeadPilot.advance]
  change Bell.gate (HeadPilot.live (s+k))=true ↔ _
  rw [now]
  exact Bell.pulse p (payload p u) u.length v

theorem tick (p : Target) (w : Word) (t : Nat) :
    Alarm (run (Bell.input p w) t) ↔
      ∃ u v, check p 0 w u v=true ∧ t=date p w u v ∧ p.marked (state p u.length v) := by
  rw [alarm,when]
  constructor
  · rintro ⟨⟨u,v,h,rfl⟩,g⟩
    exact ⟨u,v,h,rfl,(raw h).mp g⟩
  rintro ⟨u,v,h,rfl,g⟩
  exact ⟨⟨u,v,h,rfl⟩,(raw h).mpr g⟩

theorem detects (p : Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, Alarm (run (Bell.input p w) t) := by
  rw [launch]
  constructor
  · rintro ⟨u,v,h,g⟩
    exact ⟨_,(tick ..).mpr ⟨u,v,h,rfl,g⟩⟩
  rintro ⟨t,h⟩
  obtain ⟨u,v,y,_,g⟩ := (tick ..).mp h
  exact ⟨u,v,y,g⟩

theorem absolute (h : check p 0 w u v=true)
    {l r : Int} (a : Edge (run (Bell.input p w) (date p w u v)) l)
    (b : Front (run (Bell.input p w) (date p w u v)) r) :
    origin l r=initial p w ∧ span l r=64*serial p u v+2 ∧
      unpack (span l r/64)=(u,v) := by
  rw [only a (leftAt ..),Rightmost.unique b (rightAt ..),original,width]
  have g := reachable h
  have f : 64*initial p w+2*date p w u v=64*serial p u v+2 := by
    unfold date;omega
  rw [f,show (64*serial p u v+2)/64=serial p u v by omega,read]
  exact ⟨rfl,rfl,rfl⟩

theorem rightNow (p : Target) (w : Word) (t : Nat)
    (g : Entry (run (Bell.input p w) t))
    {l r : Int} (a : Edge (run (Bell.input p w) t) l)
    (b : Front (run (Bell.input p w) t) r) :
    let (u,v) := unpack (span l r/64)
    program (origin l r)=p ∧ tape (origin l r)=w ∧
      iterateSource CTS.next (CTS.initial p.prog w) u.length=state p u.length v ∧
      (run (Bell.input p w) t (r+3)=true ↔ p.marked (state p u.length v)) := by
  obtain ⟨u,v,h,rfl⟩ := (when ..).mp g
  obtain ⟨e,_,y⟩ := absolute h a b
  dsimp only
  rw [e,y,installed,source,begin,legal h,Nat.zero_add,Rightmost.unique b (rightAt ..)]
  exact ⟨rfl,rfl,rfl,raw h⟩

end Rule30.Rotor.Front.Pair.Compass.Seal
