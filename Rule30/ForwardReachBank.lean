import Rule30.ForwardReachPrepare

/-!
Append any finite number of disjoint links. Each request fixes the
two pairs, the transmitting bit and an arbitrary extra distance.
One more bit sets the phase of every subsequently generated front.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

def append (x : Tape) (l : Link) (q : Bool) : Tape := fun i =>
  if i≤l.f then x i else
  if i=l.d then true else
  if l.d+4<i ∧ i≤l.d+4264 then (signal q).testBit (l.d+4264-i) else false

structure Request where
  q : Bool
  a : Pair
  b : Pair
  extra : Nat
  deriving DecidableEq, Repr

abbrev Program := Nat → Request

def limit (p : Program) : Nat → Nat
  | 0 => 37
  | n+1 => limit p n+12802+(p n).extra+4264

def slot (p : Program) (n : Nat) : Link :=
  ⟨limit p n,limit p n+12802+(p n).extra⟩

def compiled (y : Bool) (p : Program) : Nat → Tape
  | 0 => program y (p 0).q
  | n+1 => install (append (compiled y p n) (slot p n) (p (n+1)).q)
      (slot p n) (p n).a (p n).b

variable {x : Tape} {l : Link} {q y : Bool} {p : Program} {i n m : Nat}

theorem marker (g : Ready x l.f q) (d : l.f+12802≤l.d) (u : Bool) :
    Armed (append x l u) l ∧ l.command (append x l u)=q := by
  have s : Through (append x l u) x l.f := fun i h => by rw [append,if_pos h]
  obtain ⟨b,w,h,v⟩ := g
  have a := h.copy s
  have c : l.command (append x l u)=q := (a.bit 29 (by decide) b).trans v.1
  refine ⟨⟨b,d,?_,?_,w,a,?_⟩,c⟩
  · intro i j k
    rw [append,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · rw [append,if_neg (by omega),if_pos rfl]
  rw [c]
  exact v

theorem tail (x : Tape) (d : l.f+12802≤l.d) (q : Bool) (a b : Pair) :
    let z := install (append x l q) l a b
    Source z (l.d+4264) q ∧ Ready z (l.d+4264) q := by
  let z := install (append x l q) l a b
  have h : Leading z (l.d+4264) (signal q) := by
    intro i v
    unfold depth at v
    rw [behind,if_pos (by omega)]
    unfold z
    rw [untouched _ _ _ _ _ (by omega),append,if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show l.d+4264-(l.d+4264-i)=i by omega]
  have e : Edge z (l.d+4264) := by
    constructor
    · have w : (signal q).testBit 0=true := by cases q <;> decide +kernel
      exact (h.bit 0 (by decide) (by omega)).trans w
    intro i u
    unfold z
    rw [untouched _ _ _ _ _ (by omega),append,if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
  exact ⟨⟨e,_,h,(signal_warm _).2.1⟩,⟨by omega,_,h,signal_warm _⟩⟩

theorem slot_gap (p : Program) (i : Nat) :
    (slot p i).f+12802≤(slot p i).d ∧ (slot p i).d+4264=limit p (i+1) := by
  unfold slot
  exact ⟨Nat.le_add_right _ _,rfl⟩

theorem limit_le (p : Program) (e : i≤n) : limit p i≤limit p n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    change limit p i≤limit p (j+1)
    rw [limit]
    omega

theorem installed (y : Bool) (p : Program) (n : Nat) :
    Source (compiled y p n) (limit p n) (p n).q ∧
    Ready (compiled y p n) (limit p n) (p n).q := by
  cases n with
  | zero => exact ⟨program_source _ _,program_ready _ _⟩
  | succ n => exact tail (compiled y p n) (slot_gap p n).1 _ _ _

theorem unchanged (y : Bool) (p : Program) (e : i≤n) :
    Through (compiled y p n) (compiled y p i) (limit p i) := by
  induction e with
  | refl => exact fun _ _ => rfl
  | @step j e ih =>
    intro k b
    have t : k≤(slot p j).f := Nat.le_trans b (limit_le p e)
    have := (slot_gap p j).1
    change compiled y p (j+1) k=_
    rw [compiled,untouched _ _ _ _ _ (by omega),append,if_pos t]
    exact ih k b

theorem loaded (y : Bool) (p : Program) (n : Nat) :
    Loaded (compiled y p n) (limit p n) y (p 0).q :=
  ⟨limit_le p (Nat.zero_le n),unchanged y p (Nat.zero_le n)⟩

theorem prepared (y : Bool) (p : Program) (e : i<n) :
    Prepared (compiled y p n) (slot p i) (p i).q (p i).a (p i).b := by
  obtain ⟨a,b⟩ := marker (installed y p i).2 (slot_gap p i).1 (p (i+1)).q
  have h := a.installed (p i).a (p i).b
  rw [b] at h
  have := (slot_gap p i).2
  exact h.copy ((unchanged y p (show i+1≤n from e)).short (by omega))

theorem bank (y : Bool) (p : Program) (e : i<n) (m : Nat) :
    Live (compiled y p n) (limit p n) m (slot p i) ∧
    Prepared (base (compiled y p n) (limit p n) m) (slot p i) (p i).q (p i).a (p i).b := by
  have := (slot_gap p i).2
  have := limit_le p (show i+1≤n from e)
  have b : (slot p i).d+4≤limit p n := by omega
  have h := (prepared y p e).later b m
  exact ⟨⟨h.armed,Nat.le_trans b (radius_le _ (Nat.zero_le m))⟩,h⟩

theorem generated (y : Bool) (p : Program) (n : Nat) (e : i<m) :
    let x := compiled y p n
    let r := limit p n
    Live x r m (link x r i) ∧ (link x r i).command (base x r m)=(p n).q := by
  obtain ⟨h,v⟩ := installed y p n
  cases i with
  | zero =>
    obtain ⟨a,b⟩ := h.install (n:=0) v
    exact ⟨a.later e,(a.command e).trans b⟩
  | succ i => exact h.retained (by omega) e

end Rule30.ForwardReach
