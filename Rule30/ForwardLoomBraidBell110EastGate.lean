import Rule30.ForwardLoomBraidBell110DockTrip

/-! The first three cells east of the arrival header drive a
multiplexer. Its output removes or preserves the east enable
of the stationary alarm gate. -/

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

def mux (a b c : Bool) := if b then a else c
def input (a b c : Bool) := 2+4*a.toNat+8*b.toNat+16*c.toNat
def read (x : Row) := mux (x 2) (x 3) (x 4)
def header (x : Row) := Has x 0 2 2
def op : Routing.Op := ⟨7,13,1855,7⟩
def tail (y : Row) := op.load (Bell110.send.load y)
def gate (b : Bool) := Gate.packet false false true (!b)
def Hold (x : Row) (b : Bool) := Ready (view x (-9)) .low ∧ x (-1)=b

theorem safe : op.Safe := ⟨by decide,by decide,by decide +kernel⟩

theorem test : ∀a b c : Bool,∀u : Fin 16,
    Relay.test op 5 8 (input a b c) (gate (mux a b c)) u.val=true := by
  decide +kernel

variable {x y : Row} {b : Bool}

theorem packet (g : header x) : Has x 0 5 (input (x 2) (x 3) (x 4)) := by
  have e : ∀a b c : Bool,
      let z := input a b c
      z.testBit 0=false ∧ z.testBit 1=true ∧ z.testBit 2=a ∧ z.testBit 3=b ∧ z.testBit 4=c :=
    by decide
  obtain ⟨r,s,t,u,v⟩ := e (x 2) (x 3) (x 4)
  intro i h
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact r.trans (g 0 (by decide))
  · exact s.trans (g 1 (by decide))
  · exact t
  · exact u
  exact v

theorem select (h : LeftEq x (tail y)) (g : header x) :
    let z := view (run x 7) (-6)
    LeftEq z (Bell110.send.load y) ∧ Has z 0 8 (gate (read x)) := by
  obtain ⟨cmd,k⟩ := readied safe (y:=Bell110.send.load y) h
  have e : op.turn x=view (run x 7) (-6) := by
    funext i
    change run x 7 (i+7-13)=run x 7 (-6+i)
    congr 1;omega
  dsimp only
  rw [←e]
  exact ⟨k,Relay.act (k:=4) cmd (packet g) (by decide) (test _ _ _)⟩

theorem consume (h : LeftEq x (Bell110.send.load y)) (g : Has x 0 8 (gate b)) :
    LeftEq (view (run x 17) (-9)) y ∧ Hold (run x 17) (!b) := by
  obtain ⟨cmd,k⟩ := readied Bell110.safeSend h
  have z := Relay.act (m:=9) (k:=9) cmd g (by decide)
    (Gate.masked false false true (!b))
  have e : Bell110.send.turn x=view (run x 17) (-9) := by
    funext i
    change run x 17 (i+17-26)=run x 17 (-9+i)
    congr 1;omega
  rw [e] at z k
  refine ⟨k,?_,?_⟩
  · intro i l
    have p : ∀v : Bool,∀j : Fin 8,(256*v.toNat).testBit j.val=(0:Nat).testBit j.val :=
      by decide
    exact (p _ ⟨i,l⟩).symm.trans (z i (by omega))
  exact (z 8 (by decide)).symm.trans
    ((by decide : ∀u : Bool,(256*(Gate.value false false true (!u)).toNat).testBit 8=(!u)) _)

end Rule30.ForwardLoom.Braid.Bell110Dock.East
