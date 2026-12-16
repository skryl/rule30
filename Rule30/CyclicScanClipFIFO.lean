import Rule30.CyclicScanClipDisplay

/-! A complete append on three physical cells, then the next complete append. Both can be assigned independently using one cell each. The same sites show every intervening 001 on the way to the two reads. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def appendAt (x : Row) (j : Nat) := written (visit x j)

variable {x : Row} {m j : Nat} {z : Bits}

theorem At.matches (h : At x m j z) : written x=showWord x :=
  (completed h.prepared).trans h.pins.2.symm

theorem At.accepts (h : At x m j z) (l : j<2) (u : Bool) : edited x u=letter u := by
  have g := h.prepared
  rw [Clip.leading l] at g
  exact accepted g u

theorem literal (m : Nat) (z : Bits) (e : Row) (j : Nat) :
    let x := seed m z e
    (∃s,current m z (3*j)=beginTape (seen x j++s) ∧
         current m z (3*j+3)=beginTape (s++appendAt x j)) ∧
      seen x (j+span m)=appendAt x j := by
  have g : appendAt (seed m z e) j=sent (seed m z e) j := (visits m z e j).matches
  dsimp only
  rw [g]
  exact every m z e j

theorem fifo (h : At x m 0 z) (u : Bits) :
    let w := resume x u.1
    let y := pair x u
    let r := rewind m x u
    read x=letter z.1 ∧ read w=letter z.2 ∧
    edited x u.1=letter u.1 ∧ edited w u.2=letter u.2 ∧
    (∀j,j<m → seen y j=idle ∧ appendAt y j=idle) ∧
    read r=edited x u.1 ∧ read (visit r 1)=edited w u.2 ∧
    written r=letter (!u.1) ∧ written (visit r 1)=letter (!u.2) := by
  have g := h.set (leading (by decide) _) u.1
  have a := h.accepts (by decide) u.1
  have b := g.accepts (by decide) u.2
  have s := h.lap u
  obtain ⟨c,_,d,f,_,i⟩ := s.initial
  have w : written (visit (rewind m x u) 1)=showWord (visit (rewind m x u) 1) :=
    s.next.matches
  refine ⟨h.initial.1,(g.leading (by decide)).1,a,b,?_,c.trans a.symm,f.trans b.symm,
    s.matches.trans d,w.trans i⟩
  intro j l
  have p := idleHeld (h.pending u) l
  exact ⟨p.1,((h.pending u).held (Nat.le_of_lt l)).matches.trans p.2⟩

theorem common (m : Nat) :
    ∃u d : Nat,0<d ∧ ∀z : Bits,∀e : Row,∀i : Int,
      i≤ -1-↑u → seed m z e (i-d)=seed m z e i := by
  obtain ⟨a,b,c,_,q⟩ := (periodic m).west
  exact ⟨a,b,c,fun z e => q (store z) e⟩

end Rule30.CyclicScan.Clip
