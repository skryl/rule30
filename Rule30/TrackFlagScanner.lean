import Rule30.TrackFlagStripe
import Rule30.DoubleRelayBobbinTrackTwinSource

/-! A one-bit streaming test on a predetermined path. During trial j
the sampled site stays fixed at d(j)+5T(j). Its entire schedule uses
the binary length of the tick, shifts and fixed arithmetic. -/
namespace Rule30.TrackFlag.Scanner
open Stripe (high)
set_option Elab.async false
set_option maxHeartbeats 1900000

/-- A closed constant, shielded from evaluation by arithmetic tactics. -/
opaque size : {n : Nat // n=DoubleRelay.Bobbin.Track.Twin.Fixed.P.length} := ⟨_,rfl⟩
def offset := 3*size.val+32
def start (j : Nat) := 2^(24*j+offset)
def last (j : Nat) := 5*start j+1
def label (t : Nat) := (t.log2-offset)/24
def mark (j : Nat) : Int := 13245+↑(8*j:Nat)
def column (j : Nat) := mark j+↑(5*start j:Nat)
def site (t : Nat) := column (label t)
def sample (x : Row) (t : Nat) := run x t (site t)

/-- One bit before the tick. Each trial reinitializes it by its first
sample. The final low is checked once and the bit then holds until
the next trial. -/
def remember (x : Row) : Nat → Bool
  | 0 => false
  | t+1 =>
    if t=last (label t) then remember x t && !sample x t
    else if last (label t)<t then remember x t
    else (decide (t=start (label t)) || remember x t) && sample x t

def fire (x : Row) (t : Nat) :=
  decide (t=last (label t)) && remember x t && !sample x t

theorem pos (j : Nat) : 0<start j := Nat.two_pow_pos _

theorem even (j : Nat) : start j%2=0 := by
  rw [start,show 24*j+offset=24*j+(offset-1)+1 by unfold offset;omega,
    Nat.pow_succ,Nat.mul_mod_left]

variable {j t : Nat}

theorem region (a : start j≤t) (b : t<start (j+1)) : label t=j := by
  have e := pos j
  have u := (Nat.le_log2 (by omega : t≠0)).mpr a
  have v := (Nat.log2_lt (by omega : t≠0)).mpr b
  unfold label
  omega

theorem next (j : Nat) : start (j+1)=start j*16777216 := by
  rw [start,start,show 24*(j+1)+offset=24*j+offset+24 by omega,Nat.pow_add (2:Nat) (24*j+offset) 24]

theorem fixed (a : start j≤t) (b : t≤last j) : label t=j := by
  apply region a
  rw [next]
  unfold last at b
  have := pos j
  omega

theorem identity (j : Nat) : label (last j)=j := fixed (by unfold last;omega) (by omega)

theorem reading (x : Row) (j r : Nat) (u : r≤4*start j+1) :
    sample x (start j+r)=run (run x (start j)) r (column j) := by
  rw [sample,site,fixed (j:=j) (by omega) (by unfold last;omega),run_add]

theorem memory (x : Row) (j r : Nat) (u : r≤4*start j) :
    remember x (start j+r+1)=true ↔ ∀i≤r,run (run x (start j)) i (column j)=true := by
  induction r with
  | zero =>
    rw [remember,fixed (j:=j) (by omega) (by unfold last;omega),
      if_neg (by unfold last;omega),if_neg (by unfold last;omega),decide_eq_true (by omega),
      Bool.true_or,Bool.true_and,show sample x (start j)=run (run x (start j)) 0 (column j) from reading x j 0 (by omega)]
    exact ⟨fun h i a => by rw [show i=0 by omega];exact h,fun h => h _ (by omega)⟩
  | succ r ih =>
    rw [remember,fixed (j:=j) (by omega) (by unfold last;omega),
      if_neg (by unfold last;omega),if_neg (by unfold last;omega),decide_eq_false (by omega),
      Bool.false_or,reading _ _ _ (by omega),Bool.and_eq_true,
      show start j+(r+1)=start j+r+1 by omega,ih (by omega)]
    constructor
    · rintro ⟨a,b⟩ i h
      rcases Nat.eq_or_lt_of_le h with rfl|l
      · exact b
      exact a _ (by omega)
    exact fun h => ⟨fun i a => h i (by omega),h _ (by omega)⟩

theorem checked (x : Row) (j : Nat) :
    fire x (last j)=true ↔ high (run x (start j)) (mark j+↑(start j+4*start j:Nat)) (4*start j) := by
  rw [fire,identity,decide_eq_true rfl,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true',
    show last j=start j+4*start j+1 by unfold last;omega,
    memory _ _ _ (by omega),Nat.add_assoc,reading _ _ _ (by omega),
    show start j+4*start j=5*start j by omega]
  rfl

theorem due {x : Row} (e : fire x t=true) : t=last (label t) := by
  rw [fire,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  exact e.1.1

theorem witness {x : Row} (v : fire x t=true) :
    x (mark (label t)-1)=true ∧ x (mark (label t))=true := by
  have h := v
  rw [due v] at h
  exact Stripe.boundary ((checked _ _).mp h) (even _) (pos _)

theorem held (x : Row) (a : last j<t) (b : t<start (j+1)) :
    remember x t=fire x (last j) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have g : start j≤t := by unfold last at a;omega
    have e := region g (show t<start (j+1) by omega)
    rw [remember,e]
    rcases Nat.eq_or_lt_of_le (show last j≤t by omega) with rfl|l
    · rw [if_pos rfl,fire,identity,decide_eq_true rfl,Bool.true_and]
    rw [if_neg (by omega),if_pos l]
    exact ih l (by omega)

end Rule30.TrackFlag.Scanner
