import Rule30.DoubleRelayBobbinTrackSoloFenceReefChain

/-! A second channel behind the cap. Every transition is checked against all assignments to the next unseen positions. Two disjoint stable classes exchange on each six-tick flight. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Reply
open Packet
open Plan.Packed (join pack pack_bit pack_lt)

/-- Finite sets of allowed low-first fragments. No restriction on
the next bit or any farther eastern positions. -/
def Slot (x : Row) (d : Int) (w : Nat) (vs : List Nat) :=
  ∃z,z∈vs ∧ Has x d w z

def check (p a t u w l : Nat) (S T : List Nat) :=
  S.all fun b => (List.range (2^l)).all fun e =>
    let word := join 1 p a (join 1 u b e)
    T.contains (evolve word t % 2^w)

variable {x : Row} {d : Int} {p a t u w l : Nat} {S T : List Nat}

theorem Slot.pass (h : Slot x d u S) (s : Has x (d-p) p a)
    (g : w+2*t≤p+(u+l)) (k : check p a t u w l S T=true) :
    Slot (run x t) (d-p+t) w T := by
  obtain ⟨v,b,q⟩ := h
  let f (j : Nat) := x (d+↑u+j)
  have y : Has x (d+↑u) l (pack f l) := by
    intro i e
    rw [pack_bit,decide_eq_true e,Bool.true_and]
  have r := q.append y
  have m := s.append (b:=join 1 u v (pack f l)) (m:=u+l) (by
    rw [Int.sub_add_cancel];exact r)
  have z := List.all_eq_true.mp (List.all_eq_true.mp k v b) (pack f l)
    (List.mem_range.mpr (pack_lt f l))
  refine ⟨_,List.contains_iff_mem.mp z,?_⟩
  intro i e
  rw [Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and]
  exact m.after t g i e

def mid (b : Bool) := if b then [13,57] else [2,26,58]
def sent (b : Bool) := if b then [36,132] else [68,196,228]
def start (b : Bool) := if b then [12,148,204,396,524,660,716,780]
  else [188,364,620,700,876,956]
def stage1 (b : Bool) := if b then [68,324,580,708,964] else [468,660,852,916,980]
def stage2 (b : Bool) := if b then [228,740] else [324,964]

/-- At a settled crossing, bit six carries the branch. -/
def band (b : Bool) := if b then [228,740,996] else [548,804]

open Script (code token)

theorem firstCode : ∀b,check 9 6 6 3 6 6 [code (token b)] (mid b)=true := by
  decide +kernel
theorem secondCode : ∀b,check 9 0x9f 6 6 8 5 (mid b) (sent b)=true := by
  decide +kernel
theorem enter : ∀b,check 7 0x47 5 8 10 5 (sent b) (start b)=true := by
  decide +kernel
theorem firstMove : ∀b,check 9 0x79 6 10 10 3 (start b) (stage1 b)=true := by
  decide +kernel
theorem secondMove : ∀b,check 9 0x79 6 10 10 3 (stage1 b) (stage2 b)=true := by
  decide +kernel
theorem thirdMove : ∀b,check 9 0x79 6 10 10 3 (stage2 b) (band (!b))=true := by
  decide +kernel
theorem stable : ∀b,check 9 0x79 6 10 10 3 (band b) (band (!b))=true := by
  decide +kernel

end Reply

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
