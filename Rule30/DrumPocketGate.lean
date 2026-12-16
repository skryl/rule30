import Rule30.DrumPocket

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! A checked quiet instruction preserves or exchanges the two
live bits while suppressing the normal early and late pulses.
At every tick both possible eastern neighbors are allowed. -/
open March (joined cropped dedup)
open March.Fifo (trim)
open Center (driven)

def rest : Slot → Slot
  | .first => .spare
  | b => b

def next (c : Op) (b : Slot) (d : Bool) : Slot :=
  match c with
  | .send => turn b d
  | .hold => rest b
  | .skip => turn b false

def cuts (c : Op) (b : Slot) :=
  match c,b with
  | .hold,.low => 0x393c80ca8f
  | .hold,.first => 0xc4c0725ff
  | .hold,.second => 0x4ac2dd4d48
  | .hold,.both => 0x186ce1498f
  | .hold,.spare => 0xc4c0724ff
  | _,.low => 0x39e1f00ac9
  | _,.first => 0x485cbf3381
  | _,.second => 0x1e8c813273
  | _,.both => 0x148c9c097f
  | _,.spare => 0x485ca1cb4b

def options (c : Op) (b : Slot) (t w x : Nat) :=
  [driven x ((west c).testBit t)%2^(trim (cuts c b) t w),
   driven (x+2^w) ((west c).testBit t)%2^(trim (cuts c b) t w)]

def quiet (c : Op) (t w x : Nat) :=
  decide (((west c).testBit t=true ∨ x.testBit 0=(east c).testBit t) ∧
    (t=17 → 11<w ∧ x.testBit 11=false) ∧
    (t=24 → 12<w ∧ x.testBit 12=true) ∧ (t=25 → 11<w ∧ x.testBit 11=false))

def verify (c : Op) (b : Slot) (t w : Nat) : Nat → List Nat → Bool
  | 0,s =>
    decide (size (next c b false)≤w) &&
    s.all (fun x=>x%2^size (next c b false) == token (next c b false))
  | k+1,s => s.all (quiet c t w) && verify c b (t+1) (trim (cuts c b) t w)
      k (s.flatMap (options c b t w)).eraseDups

def Inside (c : Op) (b : Slot) (z : Row) (t : Nat) :=
  ∃w s,word z (-19) w∈s ∧ verify c b t w (39-t) s=true

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem checked (c : Op) (b : Slot) (h : c≠.send) :
    verify c b 0 (18+size b) 39 [head c%262144+2^18*token b]=true := by
  cases c
  · contradiction
  all_goals cases b <;> decide +kernel

variable {z p : Row} {b : Slot} {c : Op} {t w : Nat}

theorem room {n : Nat} {s : List Nat} (e : verify c b t w n s=true) : size (next c b false)≤w := by
  induction n generalizing t w s with
  | zero =>
    rw [verify,Bool.and_eq_true] at e
    exact of_decide_eq_true e.1
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at e
    have m := ih e.2
    unfold trim at m
    split at m <;> omega

theorem state {n : Nat} {s : List Nat} (g : word z (-19) w∈s)
    (e : verify c b t w (n+1) s=true) :
    ((west c).testBit t=true ∨ z (-19)=(east c).testBit t) ∧
    (t=17 → z (-8)=false) ∧ (t=24 → z (-7)=true) ∧ (t=25 → z (-8)=false) := by
  have r := room e
  have m : 0<size (next c b false) := by cases next c b false <;> decide
  rw [verify,Bool.and_eq_true] at e
  have h := List.all_eq_true.mp e.1 _ g
  unfold quiet at h
  have f := of_decide_eq_true h
  refine ⟨?_,?_,?_,?_⟩
  · have v := f.1
    rw [Center.word_bit _ _ (by omega : 0<w)] at v
    exact v
  · intro a
    have v := (f.2.1 a).2
    rw [Center.word_bit _ _ (f.2.1 a).1] at v
    exact v
  · intro a
    have v := (f.2.2.1 a).2
    rw [Center.word_bit _ _ (f.2.2.1 a).1] at v
    exact v
  intro a
  have v := (f.2.2.2 a).2
  rw [Center.word_bit _ _ (f.2.2.2 a).1] at v
  exact v

end Rule30.MovingReel.Pocket
