import Rule30.TrackDuetController
import Rule30.TrackLyricEdge

/-! A single scalar for the external observer. Its low set bit gives
the command rank and its high set bit gives the write extent. A single
moving cell of the unedited orbit supplies each head. -/
namespace Rule30.TrackLyric.Sender
open Rotor.Front.Pair.Compass
open Queue (body launch limit skip production)
open HiddenTile.Ivy.Fifo (Word line)
open TrackDuet (blockTime Ongoing)
open ForwardLoom.Spur (heads)
open TrackChorus (A)
open TrackNeedle (level)
set_option Elab.async false
set_option maxHeartbeats 550000

def normalized (a : Nat) := a / 2^(level a)
def sampleAt (a : Nat) := 4*blockTime*a-3*normalized a
def probe (x : Row) (b : Int) (a : Nat) := run x (sampleAt a) (b+sampleAt a)
def advance (P : CTS.Program) (a : Nat) (bit : Bool) :=
  a+(skip (level a) bit + 2^(a.log2+1)*body (production P (level a) bit))

def cursor (P : CTS.Program) (x : Row) (b : Int) (seed : Nat) : Nat → Nat
  | 0 => seed
  | k+1 =>
    let a := cursor P x b seed k
    advance P a (probe x b a)

/-- No phase or extent field is carried between commands. -/
theorem phase (j : Nat) (w : Word) : level (launch j w)=j := by
  rw [TrackNeedle.level,Queue.launch,Nat.add_sub_cancel]
  exact (Queue.selected j w).symm

theorem extent {w : Word} (h : w≠[]) (j : Nat) : (launch j w).log2+1=limit j w := by
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil h
  have pos := (Queue.range j (b::t)).1
  have e := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr (TrackNeedle.strict j b t)
  have low := (TrackNeedle.full j (b::t)).1
  have high : limit j (b::t)≤(launch j (b::t)).log2+1 := by
    have h := (Nat.log2_lt (Nat.ne_of_gt pos)).mp
      (Nat.lt_succ_self (launch j (b::t)).log2)
    apply Classical.byContradiction
    intro g
    have := Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : (launch j (b::t)).log2+1+1≤limit j (b::t))
    rw [Nat.pow_succ] at this
    omega
  omega

theorem value (j : Nat) (w : Word) : normalized (launch j w)=body w+1 := by
  rw [normalized,phase,Queue.formula,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem bounded (a : Nat) : normalized a≤a := Nat.div_le_self _ _

theorem observed {x : Row} {b : Int} (g : Edge.Start x b) (a : Nat) :
    probe x b a=decide (2≤normalized a%4) := by
  rw [probe,Edge.tap g]
  have := bounded a
  rw [show sampleAt a%4=normalized a%4 by unfold sampleAt blockTime;omega]

theorem read {x : Row} {b : Int} (g : Edge.Start x b) (j : Nat) (c : Bool) (t : Word) :
    probe x b (launch j (c::t))=c := by
  rw [observed g,value,Queue.body]
  cases c <;> simp [Bool.toNat] <;> omega

variable {P : CTS.Program} {u : Word} {x : Row} {b : Int}
  (q : Ongoing P u) (g : Edge.Start x b)

include q g in
theorem fromAge (k : Nat) : probe x b (A P u k)=heads P u k := by
  obtain ⟨c,t,h⟩ := List.exists_cons_of_ne_nil (q k)
  rw [A,heads,h,List.headD_cons,read g]

include q g in
theorem accurate (k : Nat) : cursor P x b (body u+1) k=A P u k := by
  induction k with
  | zero =>
    rw [cursor,A,Queue.formula]
    simp [line,HiddenTile.Ivy.Fifo.config,iterateSource,CTS.initial]
  | succ k ih =>
    rw [cursor]
    simp only [ih,fromAge q g k,advance]
    rw [TrackChorus.advance (q k),TrackChorus.move,A,phase,extent (q k)]

include q g in
theorem measured (k : Nat) :
    probe x b (cursor P x b (body u+1) k)=heads P u k := by
  rw [accurate q g,fromAge q g]

end Rule30.TrackLyric.Sender
