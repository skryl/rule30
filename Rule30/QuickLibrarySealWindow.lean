import Rule30.QuickLibrarySealPack

/-!
Trace an arbitrary row with the period-nine right exterior on the
packed strip from ray −3 through 25. All lower rays are free.
-/
namespace Rule30.Quick.Seven.Library.Seal.Card
open Braid Plan.Packed

def Track (x : Row) (z u : Nat) := ∀ i<29, bit 64 z i u=x (↑i-3)

def Tail (x : Row) := ∀ j>16, x (j+9)=x j

variable {x : Row} {z u : Nat}

theorem Tail.next (a : Tail x) : Tail (moving x 1) := by
  intro i hi
  rw [←Nat.zero_add 1,moving_step,moving_step,moving_zero,a _ hi,
    show i+9+1=i+1+9 by omega,show i+9+2=i+2+9 by omega,a _ (by omega),a _ (by omega)]

theorem Tail.all (a : Tail x) (k : Nat) : Tail (moving x k) := by
  induction k with
  | zero => rwa [moving_zero]
  | succ n ih => rw [moving_add]; exact ih.next

private theorem extra (h : Track x z u) (hu : u<64) (a : Tail x) (i : Nat) (hi : i<31) :
    bit 64 (join 64 29 z ((z >>> 1280) &&& ones 128)) i u=x (↑i-3) := by
  by_cases e : i<29
  · rw [join_left hu e,h i e]
  rw [join_right (by omega),bit,Nat.testBit_and,ones_bit,decide_eq_true (by omega),Bool.and_true,
    Nat.testBit_shiftRight,show 1280+(64*(i-29)+u)=64*(i-9)+u by omega]
  change bit 64 z (i-9) u=_
  rw [h _ (by omega),show (↑i:Int)-3=(↑(i-9):Int)-3+9 by omega,a _ (by omega)]

theorem Track.next (h : Track x z u) (hu : u<64) (a : Tail x) :
    Track (moving x 1) (stepWord z) u := by
  intro i hi
  rw [stepWord,update_bit,extra h hu a _ (by omega),extra h hu a _ (by omega),
    extra h hu a _ (by omega),←Nat.zero_add 1,moving_step,moving_zero]
  unfold localRule
  rw [show (↑(i+1):Int)-3=↑i-3+1 by omega,show (↑(i+2):Int)-3=↑i-3+2 by omega]

theorem Track.all (h : Track x z u) (hu : u<64) (a : Tail x) (k : Nat) :
    Track (moving x k) (go z k) u := by
  induction k generalizing x z with
  | zero => rwa [go,moving_zero]
  | succ n ih =>
    rw [Nat.add_comm n 1,moving_add,Nat.add_comm 1 n,go]
    exact ih (h.next hu a) a.next

theorem Track.change (h : Track x z u) (hu : u<64) :
    Track (edit x 1) (z ^^^ (ones 64 <<< 256)) u := by
  intro i hi
  rw [edit,←h i hi,bit,bit,Nat.testBit_xor,Nat.testBit_shiftLeft,ones_bit]
  by_cases b : i=4
  · simp [b,hu,show 256≤64*4+u by omega,show 256+u-256=u by omega]
  rw [if_neg (by omega)]
  by_cases c : i<4
  · simp [show ¬256≤64*i+u by omega]
  simp [show ¬64*i+u-256<64 by omega]

def upper (i j : Bool) : Nat := 0x86fc+4096*i.toNat+16384*j.toNat

def right (i j : Bool) : Row := fun k => if k≤16 then (upper i j).testBit (k-1).toNat else plate k

def Ready (x : Row) (i j : Bool) := Upper 0 x (right i j)

def raw (x : Row) : Bool := x (-3)

def index (i j : Bool) (a : Bits) (d : Bool) :=
  d.toNat+2*a.2.2.toNat+4*a.2.1.toNat+8*a.1.toNat+16*i.toNat+32*j.toNat

def lane (x : Row) (i j : Bool) := index i j (read x 0) (raw x)

theorem index_lt (i j : Bool) (a : Bits) (d : Bool) : index i j a d<64 := by
  rcases a with ⟨a,b,c⟩; decide +revert

theorem lane_lt (x : Row) (i j : Bool) : lane x i j<64 := index_lt _ _ _ _

variable {i j : Bool}

theorem Ready.above (g : Ready x i j) : Upper 16 x plate := by
  intro k hk
  rw [g _ (by omega),right,if_neg (by omega)]

theorem Ready.period (g : Ready x i j) : Tail x := by
  intro k hk
  rw [g.above _ (by omega),g.above _ hk,nine]

theorem Ready.literal (g : Ready x i j) : x 13=i ∧ x 15=j := by
  have b (i j : Bool) : right i j 13=i ∧ right i j 15=j := by decide +revert +kernel
  rw [g _ (by decide),g _ (by decide)]
  exact b _ _

def initial (i j : Bool) (a : Bits) (d : Bool) :=
  put (right i j) 0 a (fun k => if k= -3 then d else plate k)

set_option maxHeartbeats 1500000 in
private theorem word (i j : Bool) (a : Bits) (d : Bool) (k : Fin 29) :
    bit 64 seed k.val (index i j a d)=initial i j a d (↑k.val-3) := by
  rcases a with ⟨a,b,c⟩
  cases i <;> cases j <;> decide +revert +kernel

theorem Ready.track (g : Ready x i j) : Track x seed (lane x i j) := by
  intro k hk
  have h := word i j (read x 0) (raw x) ⟨k,hk⟩
  dsimp only at h
  rw [lane,h,initial,put]
  split
  next e => exact (g _ e).symm
  next e =>
    rcases show (↑k:Int)-3=0 ∨ (↑k:Int)-3= -1 ∨ (↑k:Int)-3= -2 ∨ (↑k:Int)-3= -3 by omega with a|a|a|a <;>
      rw [a] <;> rfl

theorem Ready.sample (g : Ready x i j) (t : Nat) : Track (moving x t) (go seed t) (lane x i j) :=
  g.track.all (lane_lt _ _ _) g.period _

end Rule30.Quick.Seven.Library.Seal.Card
