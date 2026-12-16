import Rule30.TrackChimeFrostStripPadding

/-! Grouped startup filters. Each post has one fixed command and two
bounded counters. Its wire choices see only local pulses. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Op := Fin 4 × Fin 81
abbrev Streams := Wire × Wire
def idle : Op := (3,0)
def digit (b : Bool) : Op := (3,if b then 2 else 1)

def power (d : Op) :=
  if d.1.val<2 then d.2.val else
    if d.1.val=2 then 3*d.2.val else if d.2.val=0 then 0 else 3

def offset (d : Op) :=
  if d.1.val=0 then 0 else
  if d.1.val=1 then 2^d.2.val-1 else
  if d.1.val=2 then Snap.pack (Pin.zeros d.2.val) else
  if d.2.val=0 then 0 else Snap.letter (decide (d.2.val=2))

def pick (f : Wire) (d : Op) : Wire := Divider.choose f (2^power d) (offset d)
def shift (s : Streams) (d : Op) : Streams :=
  (if d.1.val<2 then pick s.1 d else s.1,pick s.2 d)

theorem skip (s : Streams) : shift s idle=s := by
  refine Prod.ext rfl (funext fun t => ?_)
  change Divider.choose s.2 1 0 t=_
  simp [Divider.choose,Nat.mod_one]

theorem one (s : Streams) (b : Bool) :
    shift s (digit b)=(s.1,Divider.choose s.2 8 (Snap.letter b)) := by
  cases b <;> rfl

theorem batchA (s : Streams) (a : Fin 81) :
    shift s (0,a)=(Divider.choose s.1 (2^a.val) 0,Divider.choose s.2 (2^a.val) 0) := rfl

theorem batchB (s : Streams) (a : Fin 81) :
    shift s (1,a)=(Divider.choose s.1 (2^a.val) (2^a.val-1),Divider.choose s.2 (2^a.val) (2^a.val-1)) := rfl

theorem batchZ (s : Streams) (a : Fin 81) :
    shift s (2,a)=(s.1,Snap.mask (Pin.zeros a.val) s.2) := by
  change (s.1,Divider.choose s.2 (2^(3*a.val)) (Snap.pack (Pin.zeros a.val)))=_
  rw [Nat.pow_mul,Snap.mask,Pin.length]

def cycle := 2^240
abbrev Slot := Fin cycle
abbrev Post := Op × Slot × Slot

theorem divides (d : Op) : 2^power d ∣ cycle := by
  apply Nat.pow_dvd_pow
  unfold power
  split <;> try split <;> try split
  all_goals omega

def inc (c : Slot) (b : Bool) : Slot :=
  ⟨(c.val+b.toNat)%cycle,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
def test (d : Op) (c : Slot) (b : Bool) :=
  b && decide (c.val%2^power d=offset d)

def act (r : Post) (v : Grid.Pair) : Post × Grid.Pair :=
  ((r.1,inc r.2.1 v.1,inc r.2.2 v.2),
    if r.1.1.val<2 then test r.1 r.2.1 v.1 else v.1,test r.1 r.2.2 v.2)

def atTick (s : Streams) (n : Nat) : Grid.Pair := (s.1 n,s.2 n)
def memory (s : Streams) (d : Op) (n : Nat) : Post :=
  (d,Divider.slot s.1 cycle (Nat.two_pow_pos _) n,Divider.slot s.2 cycle (Nat.two_pow_pos _) n)

theorem counts (f : Wire) (n : Nat) :
    inc (Divider.slot f cycle (Nat.two_pow_pos _) n) (f n)=
      Divider.slot f cycle (Nat.two_pow_pos _) (n+1) :=
  Fin.ext (Divider.localSlot f cycle (Nat.two_pow_pos _) n).symm

theorem passed (f : Wire) (d : Op) (n : Nat) :
    test d (Divider.slot f cycle (Nat.two_pow_pos _) n) (f n)=pick f d n := by
  simp only [test,Divider.slot,Nat.mod_mod_of_dvd _ (divides d),pick,Divider.choose]

theorem tick (s : Streams) (d : Op) (n : Nat) :
    act (memory s d n) (atTick s n)=(memory s d (n+1),atTick (shift s d) n) := by
  simp only [act,memory,atTick,counts,passed,shift]
  split <;> rfl

end Rule30.TrackChime.Frost.Strip
