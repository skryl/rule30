import Rule30.QueueVetoSerialStep

/-! Fresh keys can shift earlier opening dates, yet the selected
residue is stable across every later extension. Even when recomputed
on the final row its actual read precedes the recorded retry. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
namespace Deck

variable {a b : Deck} {p : CTS.Program} {w : Word} {k : Nat}

theorem Extends.residueEq (e : b.Extends k a) (g : b.At w) (l : w.length≤k+1)
    (h : line p w k≠[]) : a.residue p w k=b.residue p w k := by
  have v := e.loaded l g
  have z := Penta.Veil.earlier_live p w k h
  have f : Carry.Reader.mask a.c w.length k=Carry.Reader.mask b.c w.length k :=
    (e.taps _ (Nat.le_refl _)).2 _
  obtain ⟨d,t,u⟩ := List.exists_cons_of_ne_nil h
  rw [residue,residue,reading,reading,readAt,readAt,
    (Carry.Reader.layout p a.c w v.1 k z).1,(Carry.Reader.layout p b.c w g.1 k z).1,
    (Carry.Reader.schedule p a.c w v.1 k z).2,(Carry.Reader.schedule p b.c w g.1 k z).2,u]
  obtain ⟨i,j,r⟩ := Rekey.cross w.length k _ _ d t f
  rw [←Nat.add_mul_mod_self_left _ (period k) i,Nat.add_right_comm,r,
    Nat.add_right_comm,Nat.add_mul_mod_self_left]

theorem Extends.geometry (e : b.Extends k a) (g : b.At w) (l : w.length≤k+1)
    (h : line p w k≠[]) (L : Nat) :
    a.whenAt p w k L=b.whenAt p w k L ∧ a.sizeAt p w k L=b.sizeAt p w k L := by
  have z : a.axis k=b.axis k := by rw [axis,axis,e.2,(e.taps _ (Nat.le_refl _)).1]
  rw [whenAt,whenAt,sizeAt,sizeAt,z,e.residueEq g l h]
  exact ⟨rfl,rfl⟩

theorem readBefore (g : b.At w) (l : w.length≤k+1) (h : line p w k≠[]) (L : Nat) :
    let u := Carry.Reader.walk p b.c (w.length+k)
    1+32*readAt u<b.whenAt p w k L+1 := by
  have z := Carry.Reader.layout p b.c w g.1 k (Penta.Veil.earlier_live p w k h)
  have a : 8^(Penta.Veil.width (Carry.Reader.opening p b.c w.length k))≤Rekey.span p k := by
    apply Nat.pow_le_pow_right (by decide)
    have q := Penta.Chorus.extent p w k
    rw [z.2.1]
    omega
  have v : 8^k≤Rekey.span p k := Nat.pow_le_pow_right (by decide) (by omega)
  have u := large (b.axis k) (budget p k L) k (b.residue p w k)
  unfold offset budget at u
  dsimp only
  rw [(Carry.Reader.runs p b.c w g.1 g.2 k h).1,readAt,z.1,whenAt,start,budget]
  have r := z.2.2.2
  omega

theorem selected (g : b.At w) (h : line p w k≠[]) (L : Nat) :
    run b.x (b.whenAt p w k L+1) (site (b.sizeAt p w k L))=
      Carry.Reader.head b.c (Carry.Reader.walk p b.c (w.length+k)) := by
  rw [b.head p w k L g h,(Carry.Reader.command p b.c w g.1 g.2 k h).2.2.2.2]

theorem Extends.weaken {j : Nat} (e : b.Extends k a) (l : j≤k) : b.Extends j a :=
  ⟨fun _ z => e.1 _ (Int.le_trans (b.decreasing l) z),e.2⟩

theorem Extends.identity (a : Deck) (k : Nat) : a.Extends k a :=
  ⟨fun _ _ => rfl,rfl⟩

end Deck

end Rule30.QueueVeto.Serial
