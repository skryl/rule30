import Rule30.MovingReelReflexCode

/-!
The marker distinguishes an installed bit from the quiet tail.
Read all present frames without selecting time parities. Both
stages share this reader.
-/
namespace Rule30.MovingReel.Reflex
open DoubleRelay.Bobbin.Track (Alphabet)
open Spool (Frames select)
open Reed (frame stream mask stride read data collect)
open Center.Reverse (word)
open Sieve (Ready)

def pin (k : Nat) (j : Int) (z : Row) (i : Nat) :=
  decide (word (run z (77*i+44)) (-17) 23=0x555554) && run z (77*i+k) j

variable {z : Row} {w : List Slot}

theorem marked (a : Ready z (train w)) (i : Nat) :
    mark (run z (77*i+44)) ↔ i<w.length := by
  induction w generalizing z i with
  | nil => exact iff_of_false (still a _) (by simp)
  | cons b w ih =>
    change loaded b.1 b.2 z (train w) at a
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,timing a (fit w) (by decide)]
      simp
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (77*i),Nat.add_assoc,run_add,ih a.sent]
      simp

def Bits (u : List Slot) (x : Nat → Bool) (h : Slot → Bool) :=
  ∀i,x i=true ↔ (u.map h)[i]?=some true

theorem pins (w : List Slot) :
    Bits w (pin 32 5 (board w)) (fun r=>r.1.1) ∧
    Bits w (pin 41 6 (board w)) early ∧ Bits w (pin 44 6 (board w)) late := by
  have each (i : Nat) :
      (pin 32 5 (board w) i=true ↔ (w.map (fun r=>r.1.1))[i]?=some true) ∧
      (pin 41 6 (board w) i=true ↔ (w.map early)[i]?=some true) ∧
      (pin 44 6 (board w) i=true ↔ (w.map late)[i]?=some true) := by
    have m := marked (ready w) i
    unfold mark at m
    simp only [pin,Bool.and_eq_true,decide_eq_true_eq,m,List.getElem?_map]
    by_cases l : i<w.length
    · obtain ⟨h,_,e,g,d⟩ := visit (ready w) (List.getElem?_eq_getElem l)
      simp [d,g,e,h,l,late]
    simp [l,List.getElem?_eq_none (Nat.le_of_not_gt l)]
  exact ⟨fun i=>(each i).1,fun i=>(each i).2.1,fun i=>(each i).2.2⟩

variable {α : Type} (a : Alphabet α) (f : α → Bool) {v : Frames α}
variable {n : Nat} {x : Nat → Bool} {h : Slot → Bool}

theorem decoder (b : Bits w x h) (g : w.map h=stream a f v) (i : Nat) :
    read a x i=v[i]?.join := by
  apply Reed.symbol
  intro j l
  rw [Bool.eq_iff_iff,b _,g,Reed.bit _ _ _ _ l]

def packet (k : Nat) (z : Row) (n : Nat) :=
  collect (read a (pin k 6 z)) 0 n

theorem old (v : Frames α) (i : Nat) :
    read a (pin 32 5 (row a f v)) i=v[i]?.join :=
  decoder a f (pins _).1 (raw _ _ _ _ _) i

theorem stored (l : v.length≤n) :
    packet a 41 (row a f v) n=(thin false v).filterMap id := by
  rw [packet,←first]
  apply Reed.gathered
  · intro j;rw [Nat.zero_add]
    exact decoder a f (pins _).2.1 (primary _ _ _ _ _) _
  rw [Reed.unchanged];exact l

theorem final (l : v.length≤n) :
    packet a 44 (row a f v) n=select false (thin false v) := by
  rw [packet,←show (dual false false v).filterMap id=select false (thin false v)
    from second false false v]
  apply Reed.gathered
  · intro j;rw [Nat.zero_add]
    exact decoder a f (pins _).2.2 (secondary _ _ _ _ _) _
  rw [length];exact l

end Rule30.MovingReel.Reflex
