import Rule30.TransitSpoolWrite
import Rule30.TransitSampleTable

/-!
Store the entire truth table of the k cells immediately to the west.
All inputs to this table are free, including the two receiver bits.
The new phase choice cannot yet have reached any scratch output.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)
open StripBits (number small label)
open Experiments (pack pack_lt pack_eq)

def fill (x z : Row) : Row := fun j => if j<0 then z j else x j
def bits (v : Nat) : Row := fun j => v.testBit (-1-j).toNat
def tape (x : Row) (u : Nat) := x (-1-↑u)
def back (x : Row) (u : Nat) := x (-3-↑u)
def watch (k m p i v : Nat) := number
  (back (frame (fill (page m p) (bits v)) (time m i))) k
def colors (k : Nat) := (2^k)^(2^(k+2))*2
def shade (k m p i : Nat) :=
  pack (2^k) (watch k m p i) (2^(k+2))*2 + (op m p i).c.toNat

variable {k m p i u : Nat}

theorem colorBound (k m p i : Nat) : shade k m p i<colors k :=
  Capacity.PairBound.joint (pack_lt (fun _ => small _ _) _)
    (by cases (op m p i).c <;> decide)

theorem stable (a : i<m) (l : u≤i) (k p : Nat) :
    shade k m (p+jump m i) u=shade k m p u := by
  have timele : time m u≤HeadRelay.delay m i+1 := by
    unfold time
    rcases Nat.eq_or_lt_of_le l with e|e
    · exact e ▸ Nat.le_refl _
    exact Nat.succ_le_succ (Nat.le_of_lt (HeadRelay.later e a))
  have equal : watch k m (p+jump m i) u=watch k m p u := by
    funext v
    unfold watch
    congr 1
    funext w
    apply light_cone
    intro j _ h
    rw [fill,fill,earlier a _ _ (by omega)]
  have c : (op m (p+jump m i) u).c=(op m p u).c := by
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [e,(vary a p).2]
    rw [previous e a]
  rw [shade,shade,equal,c]

theorem stored (z : Row) (k : Nat) (j : Int) (lo : -2-↑k≤j) (hi : j<0) :
    bits (number (tape z) (k+2)) j=z j := by
  rw [bits,label _ _ _ (by omega),tape,show (-1:Int)-↑(-1-j).toNat=j by omega]

theorem readback (z : Row) {w : Nat} (l : w<k) :
    (watch k m p i (number (tape z) (k+2))).testBit w=
    frame (fill (page m p) z) (time m i) (-3-↑w) := by
  rw [watch,label _ _ _ l]
  apply light_cone
  intro j h _
  by_cases e : j<0
  · rw [fill,fill,if_pos e,if_pos e,stored _ _ _ (by omega) e]
  rw [fill,fill,if_neg e,if_neg e]

theorem pair {u : Nat} (e : shade k m p i=shade k m p u) :
    (op m p i).c=(op m p u).c ∧ ∀ (z : Row) (w : Nat), w<k →
      frame (fill (page m p) z) (time m i) (-3-↑w)=
      frame (fill (page m p) z) (time m u) (-3-↑w) := by
  obtain ⟨r,s⟩ := Capacity.PairBound.apart
    (show (op m p i).c.toNat<2 by cases (op m p i).c <;> decide)
    (show (op m p u).c.toNat<2 by cases (op m p u).c <;> decide) e
  constructor
  · exact (show ∀ a b : Bool, a.toNat=b.toNat → a=b by decide) _ _ s
  intro z w l
  rw [← readback (k:=k) z l,← readback (k:=k) z l,
    pack_eq (f:=watch k m p i) (g:=watch k m p u) (fun _ => small _ _) (fun _ => small _ _) r _ (small (tape z) _)]

end Rule30.Transit.Spool
