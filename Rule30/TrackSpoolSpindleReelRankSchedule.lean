import Rule30.TrackSpoolSpindleReelRankLabels

/-! Attach the translation-invariant filters to actual physical ordinals. -/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (printed select retained)
open Burst (Symbol took odd)
set_option maxHeartbeats 3500000

def regular (k r : Nat) := decide (2^k∣r)
def chosen (k r : Nat) := decide (2^k∣r ∧ odd r k)
def ordinal (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ordinal k i+(chosen k i).toNat
def tickets (P g : Word) (n i : Nat) :=
  if chosen n i then packets P g (ordinal n i)
  else List.replicate (P.length+2) (⟨0,none⟩ : Tag)

def showTag (K : Filter) (F : Bool → Word) (a : Symbol) (t : Tag) :=
  if K t.rank then printed F (claim t.cmd a) else []

theorem tickets_length (P g : Word) (n i : Nat) :
    (tickets P g n i).length=P.length+2 := by
  rw [tickets];split
  · exact width ..
  rw [List.length_replicate]

theorem skipped (K : Filter) (F : Bool → Word) (a : Symbol) (n : Nat) :
    (List.replicate n (⟨0,none⟩ : Tag)).flatMap (showTag K F a)=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih]
    simp [showTag,claim,printed]

variable {P g w : Word} {f : Nat → Word} {i k n : Nat} {K : Filter}
  {F : Bool → Word} {ns : List Nat}

theorem present {i : Nat} (h : chosen n i=true) : 2^n∣i :=
  (of_decide_eq_true h).1

theorem assemble
    (h : ∀r b,w[r]?=some b →
      f (i+r)=(tickets P g n (i+r)).flatMap (showTag K F (select (i+r) n b))) :
    gather f i w.length=collect (stub P g K F) (ordinal n i) (took n i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have a := h 0 b rfl
    rw [Nat.add_zero] at a
    have q := ih (i:=i+1) (fun r b p => by
      rw [show i+1+r=i+(r+1) by omega]
      exact h (r+1) b p)
    rw [List.length_cons,gather,a,tickets,q,ordinal,took]
    by_cases l : 2^n∣i ∧ odd i n
    · have e : chosen n i=true := decide_eq_true l
      rw [if_pos l,if_pos e,e,select,if_pos l.1]
      rfl
    have e : chosen n i=false := decide_eq_false l
    rw [if_neg l,if_neg (by rw [e];decide),e,skipped,List.nil_append]
    rfl

theorem outputAt (a : Fits ns (took n 0 w)) (v : Compatible K P)
    (h : ∀r b,w[r]?=some b →
      f r=(tickets P (guide ns) n r).flatMap (showTag K F (select r n b))) :
    gather f 0 w.length=walk K F 0 (generated P n w) := by
  rw [assemble (i:=0) (fun r b p => by rw [Nat.zero_add];exact h r b p)]
  exact collected v F a

theorem regular_shift (d : 2^k∣P.length) : Compatible (regular k) P := by
  intro r
  unfold regular
  apply decide_eq_decide.mpr
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.add_zero,Nat.mod_mod,
    Nat.dvd_iff_mod_eq_zero]

theorem chosen_shift (d : 2^(k+1)∣P.length) : Compatible (chosen k) P := by
  obtain ⟨m,g⟩ := d
  have e : 2^k∣P.length := ⟨2*m,by rw [g,Nat.pow_succ,Nat.mul_assoc]⟩
  intro r
  have p : 2^k∣r+P.length ↔ 2^k∣r :=
    (decide_eq_decide.mp (regular_shift e r))
  have o : odd (r+P.length) k=odd r k := by
    rw [odd,odd,g,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.add_mul_mod_self_left]
  simp only [chosen,p,o]

theorem kept (F : Bool → Word) (k i : Nat) (w : Word) :
    walk (regular k) F i w=(retained k i w).flatMap F := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [walk,ih,retained,List.flatMap_append]
    by_cases l : 2^k∣i <;> simp [regular,l]

theorem accepted (F : Bool → Word) (k i : Nat) (w : Word) :
    walk (chosen k) F i w=(took k i w).flatMap F := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [walk,ih,took,List.flatMap_append]
    by_cases l : 2^k∣i ∧ odd i k <;> simp [chosen,l]

end Rule30.TrackSpool.Spindle.Reel.Rank
