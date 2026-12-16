import Rule30.CouplerRankMotion
import Rule30.CouplerRankFuse

/-! The two relevant rank positions are decided on Flag's reference
alone. The same classification applies to all four actual inputs,
even though b changes the stride and a changes the head. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)
open Copper
open Fuse (sender count epoch payload travel setup start)
open Flag (span)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

theorem sameRef (q : Loop.Setup) : same Flag.ref (Flag.unit q true) q.k := by
  apply (sameTranslate Flag.ref (Flag.offset q.k) q.k).trans
  apply same.trans _ (sameMove (Flag.unit q true) (Flag.entry q) q.k).symm
  unfold same
  refine common ?_ ?_
  · rfl
  intro i h
  rw [translateTap] at h
  exact Flag.exposed q true i h

theorem sameUnit (q : Loop.Setup) (a b : Bool) :
    same Flag.ref (Fuse.unit q a b) q.k := by
  apply (sameRef q).trans
  unfold same
  refine common ?_ ?_
  · rfl
  intro i h
  rw [show q.k+1=Flag.rank q.k from rfl,Flag.unitTap] at h
  exact Fuse.upright q a b i h

variable (n : Nat) (a b : Bool)

theorem sameSender : same Flag.ref (sender n a b) (count n) :=
  (sameUnit (setup n) a b).trans
    (sameDelay _ (Fuse.oddScale n b) (age 0 (Fuse.input n a b)) _)

theorem allInputs (p q : Bool) : same (sender n a b) (sender n p q) (count n) :=
  (sameSender n a b).symm.trans (sameSender n p q)

theorem secondIff :
    (sender n a b).tap (count n+2)+↑(travel n b)=29 ↔ second Flag.ref (count n) := by
  rw [(sameSender n a b).1,second]
  have := Fuse.address n a b
  omega

theorem thirdIff :
    (sender n a b).tap (count n+2)+↑(travel n b)=30 ∧
    (sender n a b).tap (count n+3)+↑(travel n b)=29 ↔ third Flag.ref (count n) := by
  rw [(sameSender n a b).2,third]
  have := Fuse.address n a b
  omega

theorem reject (s : ¬second Flag.ref (count n)) (t : ¬third Flag.ref (count n))
    (k : Nat) (w : Word) : ¬parse (sender n a b) 18 (view n a b) k w=true := by
  intro h
  have q := sameSender n a b
  rcases (possible n a b k w h).2 with r|r
  · exact s (q.1.mpr r)
  exact t (q.2.mpr r)

theorem requires (k : Nat)
    (r : parse (sender n a b) 18 (view n a b) k (payload n a (!b))=true) :
    second Flag.ref (count n) := (secondIff n a b).mp (requiresSecond n a b k r)

end Rule30.Coupler.Rank
