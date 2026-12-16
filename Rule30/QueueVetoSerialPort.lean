import Rule30.QueueVetoSerialTerminal

/-! The fixed Flare west also certifies all later moving taps.
Translate the computation to the right of the fixed terminal. -/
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
open Rotor.Front.Pair.Compass.Queue.Flare

namespace Terminal

variable (b : Deck) (p : CTS.Program) (w : Word) (k L : Nat)

theorem literal (u : Nat) (i : Int) :
    run (translated b p w k L) u i=run (build b p w k L) u (i+δ b p w k L) := by
  rw [translated,Beam.translate,Int.sub_neg]

def base := -31-δ b p w k L-b.z

theorem inside : base b p w k L<b.c.d := by
  have r := lineUp b p w k L
  have f := b.low (rank k)
  unfold Deck.axis place at r
  unfold base
  omega

theorem stock :
    Base (Carry.localRow (translated b p w k L) b.z) (base b p w k L) 47 := by
  intro i h
  rw [Carry.localRow,frame,Beam.translate,literal,westOne _ _ _ _ _ _ (by unfold base at h;omega)]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  unfold base
  omega

theorem fixed :
    ∀i≥b.c.d,frame (Carry.localRow (translated b p w k L) b.z) 32 i=
      Carry.localRow (translated b p w k L) b.z i := by
  intro i h
  have a := b.low (rank k)
  have z := b.sameRays (east b p w k L) 0 i (by omega)
  rw [Ruler.origin,Ruler.origin] at z
  rw [b.sameRays (east b p w k L) _ i (by omega),z,←b.pace,b.c.H _ h]

def clock : Fast.Clock where
  x := Carry.localRow (translated b p w k L) b.z
  d := b.c.d
  P := 32
  E := 0
  H := fixed b p w k L
  B j := (b.c.d-inspect (base b p w k L) (2^(5+j))).toNat
  L j := by
    have u := interior (base b p w k L) (2^(5+j))
    have a := inside b p w k L
    rw [show (32:Nat)=2^5 by decide,←Nat.pow_add,show b.c.d-
      ↑(b.c.d-inspect (base b p w k L) (2^(5+j))).toNat=
        inspect (base b p w k L) (2^(5+j)) by omega]
    exact (stock b p w k L).changed _

def finalDeck : Deck :=
  ⟨translated b p w k L,b.z,clock b p w k L,rfl,rfl⟩

theorem extension : b.Extends k (finalDeck b p w k L) := ⟨east b p w k L,rfl⟩

theorem before (g : b.At w) (l : w.length≤k+1) (h : line p w k≠[]) :
    let u := Carry.Reader.walk p b.c (w.length+k)
    1+32*readAt u<t b p w k L := by
  have z := Carry.Reader.layout p b.c w g.1 k (Penta.Veil.earlier_live p w k h)
  have a : 8^(Penta.Veil.width (Carry.Reader.opening p b.c w.length k))≤Rekey.span p k := by
    apply Nat.pow_le_pow_right (by decide)
    have q := Penta.Chorus.extent p w k
    rw [z.2.1]
    omega
  have v : 8^k≤Rekey.span p k := Nat.pow_le_pow_right (by decide) (by omega)
  have u := large 436 (Deck.budget p k L) k (b.residue p w k)
  unfold offset Deck.budget at u
  dsimp only
  rw [(Carry.Reader.runs p b.c w g.1 g.2 k h).1,readAt,z.1,t,sample,Deck.budget]
  have r := z.2.2.2
  omega

theorem sameDate (g : b.At w) (l : w.length≤k+1) (h : line p w k≠[]) :
    t (finalDeck b p w k L) p w k L=t b p w k L := by
  rw [t,sample,(extension ..).residueEq g l h]
  rfl

theorem decision (g : b.At w) (l : w.length≤k+1) (h : line p w k≠[]) :
    let d := finalDeck b p w k L
    let u := Carry.Reader.walk p d.c (w.length+k)
    let T := t b p w k L
    1+32*readAt u<T ∧ run (build b p w k L) T (place T T)=Carry.Reader.head d.c u := by
  have v := (extension b p w k L).loaded l g
  dsimp only
  refine ⟨(sameDate b p w k L g l h) ▸ before _ p w k L v l h,?_⟩
  rw [build,Slot.same,sourceBit]
  have z := (b.value p w k L).symm.trans (b.head p w k L g h)
  rw [z,(Carry.Reader.command p _ w v.1 v.2 k h).2.2.2.2]

end Terminal

end Rule30.QueueVeto.Serial
