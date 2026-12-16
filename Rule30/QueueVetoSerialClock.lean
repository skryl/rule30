import Rule30.QueueVetoSerialClash

/-! All moving addresses of the limiting row are real physical
taps on a single clock. No tap is spliced from a different row. -/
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

namespace Setup

variable (a : Setup)

def width (j : Nat) := (a.b.c.d-(a.stage j).deck.c.tap j).toNat

theorem frozen (i : Int) (h : a.b.c.d≤i) :
    frame (Carry.localRow a.ocean a.b.z) 32 i=Carry.localRow a.ocean a.b.z i := by
  have v := a.b.low (rank (a.index 0))
  have z : a.b.Above (a.index 0) a.ocean := a.rays 0
  have e := a.b.sameRays z 0 i (by omega)
  rw [Ruler.origin,Ruler.origin] at e
  rw [a.b.sameRays z 32 i (by omega),e,←a.b.pace,a.b.c.H i h]

theorem located (j : Nat) :
    frame (Carry.localRow a.ocean a.b.z) (32*2^j) (a.b.c.d-↑(a.width j))≠
      Carry.localRow a.ocean a.b.z (a.b.c.d-↑(a.width j)) := by
  let b := (a.stage j).deck
  have z : b.z=a.b.z ∧ b.c.d=a.b.c.d := a.origins j
  have v := b.low j
  have e : a.b.c.d-↑(a.width j)=b.c.tap j := by
    change a.b.c.d-↑((a.b.c.d-b.c.tap j).toNat)=b.c.tap j
    omega
  have f : j<rank (a.index j) := by have h := a.calendar j;unfold rank;omega
  have h : b.Above (a.index j) a.ocean := a.rays j
  have g := b.c.decreasing f
  have q := b.sameRays h 0 (b.c.tap j) (Int.le_of_lt g)
  rw [Ruler.origin,Ruler.origin] at q
  rw [e,←z.1,b.sameRays h (32*2^j) _ (Int.le_of_lt g),q,←b.pace]
  exact (b.c.change j).1

def full : Deck where
  x := a.ocean
  z := a.b.z
  c := ⟨Carry.localRow a.ocean a.b.z,a.b.c.d,32,0,a.width,a.frozen,a.located⟩
  localEq := rfl
  pace := rfl

theorem supports (i : Nat) : (a.stage i).deck.Extends (a.index i) a.full :=
  ⟨a.rays i,(a.origins i).1.symm⟩

theorem loaded : a.full.At a.w :=
  (a.supports 0).loaded (a.rankAfter _).2.1 (a.prepared 0)

structure Receipt (b : Deck) (i : Nat) : Prop where
  valid : b.At a.w
  reading : b.whenAt a.p a.w (a.index i) (a.stage i).limit=a.startAt i
  size : b.sizeAt a.p a.w (a.index i) (a.stage i).limit=a.heightAt i
  earlier :
    1+32*readAt (Carry.Reader.walk a.p b.c (a.w.length+a.index i))<a.startAt i+1
  moving :
    run b.x (a.startAt i+1) (site (a.heightAt i))=
      Carry.Reader.head b.c (Carry.Reader.walk a.p b.c (a.w.length+a.index i))
  fixed : Record b.x (a.startAt i) (a.heightAt i) (a.positive i)

theorem join {b : Deck} {i : Nat} (h : (a.stage i).deck.Extends (a.index i) b)
    (r : Record b.x (a.startAt i) (a.heightAt i) (a.positive i)) : a.Receipt b i := by
  have v : a.w.length≤a.index i+1 := (a.rankAfter _).2.1
  have g := h.loaded v (a.prepared i)
  obtain ⟨d,e⟩ := h.geometry (a.prepared i) v (a.live _) (a.stage i).limit
  unfold index at d e
  refine ⟨g,d,e,?_,?_,r⟩
  · unfold startAt openAt
    rw [←d]
    exact Deck.readBefore g v (a.live _) _
  unfold startAt heightAt openAt size
  rw [←d,←e]
  exact Deck.selected g (a.live _) _

theorem receipts (i : Nat) : a.Receipt a.full i := a.join (a.supports i) (a.records i)

theorem finite {n i : Nat} (h : i<n) : a.Receipt (a.stage n).deck i :=
  a.join (a.chain (Nat.le_of_lt h)).1 (a.past h)

end Setup

end Rule30.QueueVeto.Serial
