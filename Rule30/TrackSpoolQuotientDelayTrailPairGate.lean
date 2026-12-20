import Rule30.TrackSpoolQuotientDelayTrailPairCheck
import Rule30.TrackSpoolQuotientDelayTrailSource

/-!
A sum written into two adjacent cells. The unmodified orbit
gives a binary count. A separate two-date observation works under
arbitrary edits of both addends, holding every other cell fixed.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Pair

private theorem lap (k : Nat) : Band.Layer LampStop.Octave.Half.clock 32 (bank k) 68=bank (k+1) := by
  have e := blocks ⟨k%4096,by omega⟩
  dsimp only [bank] at e
  rw [Nat.mod_mod,show k%4096%64=k%64 by omega,
    show (k%4096+1)%4096=(k+1)%4096 by omega,show (k%4096+1)%64=(k+1)%64 by omega] at e
  exact e

def circuit : Rank.Table where
  width := 32
  positive := by decide
  bank := bank
  bounded i := Nat.mod_lt _ (by decide)
  update := lap

variable {x : Row} {b d : Bool} {m : Nat}

def window (b d : Bool) := 2^32*Pace.Charge.word false+header b d
def written (b d : Bool) := Select.advance (window b d) 19
def edit (x : Row) (h g : Bool) := put (put x (-19) h) (-21) g
def changed (b d h g : Bool) := Cascade.change (Cascade.change (written b d) 13 h) 11 g

theorem mounted (z : Strip x (-32) 32 seed)
    (h : Band.Idle LampStop.Octave.Half.clock x 0 (146+68*m))
    (u : Strip (frame x (146+68*m)) 0 (Pace.Charge.room false) (Pace.Charge.word false))
    (p : m%4096=index b d%4096) :
    Strip (frame x (146+68*m)) (-32) 59 (window b d) := by
  have g : Strip (frame x (146+68*m)) (-32) 32 (state (146+68*m)) :=
    (circuit.installed z h).1
  have e : state (146+68*m)=state (146+68*index b d) := by
    unfold state bank
    rw [show (146+68*m)/68%4096=(146+68*index b d)/68%4096 by omega,
      show (146+68*m)/68%64=(146+68*index b d)/68%64 by omega,
      show (146+68*m)%68=(146+68*index b d)%68 by omega]
  rw [e,indexed] at g
  exact HiddenTile.Pace.join g u (by cases b <;> cases d <;> decide)

def Mid (x : Row) (b d : Bool) :=
  x (-19)=b ∧ x (-17)=false ∧ x (-15)=false ∧ x (-20)=false ∧ x (-21)=d

def Sum (x : Row) (b d : Bool) :=
  x (-32)=(b ^^ d) ∧ x (-31)=(b && d) ∧ x (-30)=(b && d) ∧
  x (-29)=(b && d) ∧ x (-28)=(b && d)

def Events (x : Row) (b d : Bool) :=
  frame x 1 (-21)=(b ^^ d) ∧ frame x 10 (-32)=(b || d)

private theorem checked (b d : Bool) :
    let z := written b d
    let y := Select.advance z 8
    (window b d).testBit 40=false ∧ (window b d).testBit 19=b ∧
    (window b d).testBit 20=false ∧
    (window b d).testBit 13=false ∧ (window b d).testBit 15=false ∧
    (window b d).testBit 17=false ∧
    z.testBit 13=b ∧ z.testBit 15=false ∧ z.testBit 17=false ∧
    z.testBit 12=false ∧ z.testBit 11=d ∧
    y.testBit 0=(b ^^ d) ∧ y.testBit 1=(b && d) ∧ y.testBit 2=(b && d) ∧
    y.testBit 3=(b && d) ∧ y.testBit 4=(b && d) ∧
    ∀h g : Bool,(Select.advance (changed b d h g) 1).testBit 11=(h ^^ g) ∧
    (Select.advance (changed b d h g) 10).testBit 0=(h || g) := by
  cases b <;> cases d <;> decide +kernel

theorem contact (q : Strip x (-32) 59 (window b d)) :
    Head x false b false ∧ Blank x ∧ Strip (frame x 19) (-32) 21 (written b d) := by
  obtain ⟨a,i,c,h,k,l,_⟩ := checked b d
  exact ⟨⟨(q 40 (by decide)).trans a,(q 19 (by decide)).trans i,(q 20 (by decide)).trans c⟩,
    ⟨(q 13 (by decide)).trans h,(q 15 (by decide)).trans k,(q 17 (by decide)).trans l⟩,
    Select.steps q 19⟩

theorem complete (q : Strip x (-32) 21 (written b d)) :
    Mid x b d ∧ Sum (frame x 8) b d ∧ ∀h g,Events (edit x h g) h g := by
  obtain ⟨_,_,_,_,_,_,a,i,c,r,t,f,u,v,w,l,z⟩ := checked b d
  have y : Strip (frame x 8) (-32) 5 (Select.advance (written b d) 8) := Select.steps q 8
  refine ⟨⟨(q 13 (by decide)).trans a,(q 15 (by decide)).trans i,(q 17 (by decide)).trans c,
    (q 12 (by decide)).trans r,(q 11 (by decide)).trans t⟩,
    ⟨(y 0 (by decide)).trans f,(y 1 (by decide)).trans u,(y 2 (by decide)).trans v,
    (y 3 (by decide)).trans w,(y 4 (by decide)).trans l⟩,?_⟩
  intro h g
  have s : Strip (edit x h g) (-32) 21 (changed b d h g) :=
    Cascade.edit (Cascade.edit q 13 h) 11 g
  exact ⟨(Select.steps s 1 11 (by decide)).trans (z h g).1,
    (Select.steps s 10 0 (by decide)).trans (z h g).2⟩

theorem original (s : Mid x b d) : edit x b d=x := by
  funext i
  rw [edit,put]
  split
  · subst i;exact s.2.2.2.2.symm
  rw [put]
  split
  · subst i;exact s.1.symm
  rfl

end Pair
end Rule30.TrackSpool.Quotient.Delay.Trail
