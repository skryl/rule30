import Rule30.QueueVetoSerialDeck

/-! A second command can use the same physical aperture and two
detector sites. Its preparation preserves the older clock through
this command and leaves a complete clock on the new orbit. -/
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

variable (b : Deck) (p : CTS.Program) (w : Word) (k L : Nat)

def reading := readAt (Carry.Reader.opening p b.c w.length k)
def residue := b.reading p w k%period k
def budget := L+2*Rekey.span p k
def whenAt := start (b.axis k) (budget p k L) k (b.residue p w k)
def sizeAt := heightAt (b.axis k) (budget p k L) k (b.residue p w k)
def station := prepare b.x (b.whenAt p w k L) (b.sizeAt p w k L)

theorem time : L<b.whenAt p w k L :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (later _ _ _ _).1

theorem tall : 1≤b.sizeAt p w k L := (fits ..).1

theorem point : cut (b.whenAt p w k L) (b.sizeAt p w k L)=b.axis k := (fits ..).2

theorem source : b.Above k (b.station p w k L) :=
  fun i v => east _ _ _ (b.tall p w k L) i (by rw [b.point];exact v)

theorem fixed :
    ∀i≥b.c.d,frame (Carry.localRow (b.station p w k L) b.z) 32 i=
      Carry.localRow (b.station p w k L) b.z i := by
  intro i h
  have a := b.low (rank k)
  have z := b.sameRays (b.source p w k L) 0 i (by omega)
  rw [Ruler.origin,Ruler.origin] at z
  rw [b.sameRays (b.source p w k L) _ i (by omega),z,←b.pace,b.c.H _ h]

def extend : Deck where
  x := b.station p w k L
  z := b.z
  c := Carry.build (b.station p w k L) b.z b.c.d
    (b.whenAt p w k L+deadline (b.sizeAt p w k L)+1034844) 32 1048576
    (active _ _ _ (b.tall p w k L)) (by decide) (b.fixed p w k L)
  localEq := rfl
  pace := rfl

theorem extendsAt : b.Extends k (b.extend p w k L) := ⟨b.source p w k L,rfl⟩

theorem preserves (z : b.axis k≤-884-(L:Int)) :
    Preserves (b.extend p w k L).x b.x L := fun i h => b.source p w k L i (by omega)

theorem value :
    run b.x (b.whenAt p w k L+1) (site (b.sizeAt p w k L))=
      b.c.row (b.reading p w k) (b.c.tap (rank k)) := by
  have z := b.point p w k L
  unfold cut axis at z
  let n := retry (b.axis k) (budget p k L) k (b.residue p w k)
  have e : b.whenAt p w k L=32*n := rfl
  have eq : site (b.sizeAt p w k L)=b.c.tap (rank k)+b.z+↑(1+32*n:Nat) := by omega
  rw [e,Nat.add_comm,eq,←b.literal]
  change b.c.row (b.residue p w k+period k*_) _=_
  rw [previous]
  have q := previous b.c k (b.reading p w k%period k) (b.reading p w k/period k)
  rw [Nat.mod_add_div] at q
  exact q.symm

theorem head (a : b.At w) (h : line p w k≠[]) :
    run b.x (b.whenAt p w k L+1) (site (b.sizeAt p w k L))=
      (line p w k).head?.getD false := by
  rw [b.value,reading]
  have v := Carry.Reader.read p b.c w a.1 k h
  rw [Carry.Reader.head,(Carry.Reader.layout p b.c w a.1 k (Penta.Veil.earlier_live p w k h)).1] at v
  exact v

theorem fresh (a : b.At w) (h : line p w k≠[]) :
    Record (b.extend p w k L).x (b.whenAt p w k L) (b.sizeAt p w k L)
      ((line p w k).head?=some true) := by
  apply record (b.tall p w k L)
  rw [b.head p w k L a h]
  cases (line p w k).head? with
  | none => decide
  | some d => cases d <;> decide

end Deck

end Rule30.QueueVeto.Serial
