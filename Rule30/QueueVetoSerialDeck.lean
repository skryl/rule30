import Rule30.QueueVetoSerialSignal

/-! A common spatial origin throughout the sequence. A later
installation preserves the entire upper half of the earlier
clock, hence the exact taps, startup flags, and initial masks. -/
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

structure Deck where
  x : Row
  z : Int
  c : Fast.Clock
  localEq : c.x=Carry.localRow x z
  pace : c.P=32

namespace Deck

variable (b : Deck)

def axis (k : Nat) := b.z+b.c.tap (rank k)
def At (w : Word) := Carry.Reader.Loaded b.c w ∧ Carry.Reader.Flags b.c w.length
def Above (k : Nat) (x : Row) := ∀i≥b.axis k,x i=b.x i
def Extends (k : Nat) (y : Deck) := b.Above k y.x ∧ y.z=b.z

theorem decreasing {i j : Nat} (z : i≤j) : b.axis j≤b.axis i := by
  rcases Nat.eq_or_lt_of_le z with rfl|e
  · exact Int.le_refl _
  have h := b.c.decreasing (j:=rank i) (k:=rank j) (by unfold rank;omega)
  unfold axis
  omega

theorem bound (j : Nat) : b.c.tap j+↑j≤b.c.tap 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := b.c.decrease j
    omega

theorem low (j : Nat) : b.c.tap j<b.c.d := by
  apply Int.lt_of_not_ge
  intro h
  exact (b.c.change j).1 (b.c.fixed _ _ h)

theorem literal (u : Nat) (i : Int) :
    b.c.row u i=run b.x (1+32*u) (i+b.z+↑(1+32*u:Nat)) := by
  rw [Fast.Clock.row,b.localEq,b.pace,Carry.translated,frame]

theorem sameRays {k : Nat} {x : Row} (h : b.Above k x) (u : Nat)
    (i : Int) (l : b.c.tap (rank k)≤i) :
    frame (Carry.localRow x b.z) u i=frame b.c.x u i := by
  rw [b.localEq,Carry.translated,Carry.translated]
  exact Ruler.same h _ _ (by unfold axis;omega)

variable {b}

theorem Extends.taps {a : Deck} {k : Nat} (h : b.Extends k a) (j : Nat)
    (l : j≤rank k) : a.c.tap j=b.c.tap j ∧
      ∀u,a.c.row u (a.c.tap j)=b.c.row u (b.c.tap j) := by
  have c : b.c.tap (rank k)≤b.c.tap j := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (b.c.decreasing e)
  have g (u : Nat) (i : Int) (r : b.c.tap j≤i) : a.c.row u i=b.c.row u i := by
    rw [Fast.Clock.row,a.localEq,h.2,a.pace,Fast.Clock.row,b.pace]
    exact b.sameRays h.1 _ _ (Int.le_trans c r)
  have z : Rightmost (a.c.row (2^j)) a.c.x (b.c.tap j) := by
    rw [←a.c.zero]
    constructor
    · rw [g _ _ (Int.le_refl _),g _ _ (Int.le_refl _),b.c.zero]
      exact (b.c.change j).1
    intro i l
    rw [g _ _ (by omega),g _ _ (by omega),b.c.zero]
    exact (b.c.change j).2 _ l
  have v := (a.c.change j).unique z
  exact ⟨v,fun u => by rw [v];exact g u _ (Int.le_refl _)⟩

theorem Extends.loaded {a : Deck} {w : Word} {k : Nat} (h : b.Extends k a)
    (l : w.length≤k+1) (v : b.At w) : a.At w := by
  constructor
  · intro i z
    rw [Carry.Reader.mask,(h.taps (rank i) (by unfold rank;omega)).2]
    exact v.1 i z
  intro i z
  rw [Carry.Reader.request,Penta.Veil.Boot.offset,Penta.Veil.Boot.size_start,Nat.add_sub_cancel,
    (h.taps (Penta.Veil.Boot.ray i) (by unfold Penta.Veil.Boot.ray rank;omega)).2]
  have g := v.2 i z
  rwa [Carry.Reader.request,Penta.Veil.Boot.offset,Penta.Veil.Boot.size_start,Nat.add_sub_cancel] at g

theorem Extends.trans {a c : Deck} {i j : Nat} (h : b.Extends i a)
    (v : a.Extends j c) (l : i≤j) : b.Extends i c := by
  have e : a.axis i=b.axis i := by rw [axis,axis,h.2,(h.taps _ (Nat.le_refl _)).1]
  have u := a.decreasing l
  refine ⟨?_,v.2.trans h.2⟩
  intro q z
  exact (v.1 q (by omega)).trans (h.1 q z)

end Deck

end Rule30.QueueVeto.Serial
