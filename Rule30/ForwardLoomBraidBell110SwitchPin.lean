import Rule30.ForwardLoomBraidBell110SwitchLibrary

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

/-! A selected trip emits the same eight-site byte as hold,
except for raising stop site 2. Either setting of that site
leaves the remaining program intact. -/
open Bell110 (send)

variable {x : Row} {f : Feed} {n : Nat}

def offered (x : Row) := run x 69919

theorem selected (g : Live x f n .high) (p : f n=.trip) :
    Has (offered x) 0 8 180 ∧
    offered x 1=false ∧ offered x 2=true ∧ offered x 5=true ∧ offered x 7=true := by
  have w := g.round.offer.2
  rw [p] at w
  refine ⟨w,?_⟩
  exact ⟨(w 1 (by decide)).symm,(w 2 (by decide)).symm,
    (w 5 (by decide)).symm,(w 7 (by decide)).symm⟩

theorem pin (g : Live x f n .high) (p : f n=.trip) (b : Bool) :
    Has (edit (offered x) 2 b) 0 8 (Gate.packet false b true true) := by
  have a := (selected g p).1
  intro i l
  rw [edit]
  split
  · rename_i h
    rw [show i=2 by omega]
    exact (Gate.inputs _ _ _ _).2.1
  rename_i h
  have z : ∀u : Bool,∀i : Fin 8,i.val≠2 →
      (Gate.packet false u true true).testBit i.val=(180:Nat).testBit i.val := by decide +kernel
  exact (z b ⟨i,l⟩ (by simp only;omega)).trans (a i l)

theorem both (g : Live x f n .high) (p : f n=.trip) (b : Bool) :
    Live (run (edit (offered x) 2 b) 17) f (n+1) (if b then .rise else .high) := by
  let z := edit (offered x) 2 b
  have l : LeftEq z (send.load (supply f (n+1))) := by
    intro j h
    rw [show z j=offered x j by simp [z,edit,show (2:Int)≠j by omega]]
    exact g.round.offer.1 j h
  obtain ⟨cmd,u⟩ := readied Bell110.safeSend l
  have w := Relay.act (m:=9) (k:=9) cmd (pin g p b) (by decide)
    (Gate.masked false b true true)
  have eq : send.turn z=view (run z 17) (-9) := by
    funext i
    change run z 17 (i+17-26)=run z 17 (-9+i)
    congr 1;omega
  have a : Ready (send.turn z) (stage (if b then .rise else .high)) ∧
      allowed (if b then .rise else .high) (send.turn z 8) := by
    apply encoded
    cases b <;> exact w
  rw [eq] at a u
  exact ⟨u,a⟩

theorem only (g : Live x f n .high) (p : f n=.trip) (j : Int) :
    edit (offered x) 2 false j≠offered x j ↔ j=2 := by
  by_cases h : j=2
  · simp [edit,h,(selected g p).2.2.1]
  simp [edit,Ne.symm h,h]

theorem decisive (g : Live x f n .high) (p : f n=.trip) (b : Bool) :
    Cert.detector.fires (run (edit (offered x) 2 b) 1338) ↔ b=true := by
  have q := both g p b
  have r : Cert.detector.fires (run (run (edit (offered x) 2 b) 17) 1321) ↔ b=true := by
    constructor
    · intro z
      have u := ((q.local (t:=1321) (by decide)).mp (Cert.implies z)).2
      cases b <;> first | rfl | contradiction
    intro z
    subst b
    exact q.round.shows
  rwa [←run_add] at r

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
