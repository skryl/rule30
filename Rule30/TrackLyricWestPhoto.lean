import Rule30.TrackLyricWestRoom
import Rule30.TrackPairReadPosition

/-! One path, computed from the raw time. Every chosen sample is an
exact replay of the corresponding physical observation on the original
unedited Queue row. The only constants in the path are the panel
period and its fixed source. No tap is evaluated by the reader. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open TrackPairRead.Serial (deep)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

def exponent (p : CTS.Program) (q i d : Nat) := 8*slot p q i+d
def lag (q d : Nat) := q+8^(Digits.first q)*(if d%4=0 then 7 else 3)
def date (p : CTS.Program) (q i d : Nat) :=
  period p*(lag q d+2^(exponent p q i d))
def epoch (p : CTS.Program) (t : Nat) := (t/period p).log2
def path (p : CTS.Program) (t : Nat) : Int :=
  (Queue.panel p).source-column p (epoch p t/8)-1+t
def signal (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)
def picture (p : CTS.Program) (k : Nat) (v : Word) (i d : Nat) :=
  let a := Queue.panel p
  a.after (a.deck (3*k) v) (2^(3*k)*(if d%4=0 then 7 else 3)) (TrackPairRead.Serial.offset a i)

variable {p : CTS.Program} {w v : Word} {q n k i j d e : Nat}

theorem deepEnough (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) (i d : Nat) :
    i<exponent p q i d ∧ lag q d<2^(exponent p q i d) := by
  have a := dateBound p h
  rw [lag,Digits.decoded h]
  have z : exponent p q i d<2^(exponent p q i d) := Nat.lt_two_pow_self
  unfold exponent slot at *
  split <;> omega

theorem scheduled (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) (i d : Nat) :
    epoch p (date p q i d)=exponent p q i d := by
  rw [epoch,date,Nat.mul_div_cancel_left _ (positive p)]
  have z := (deepEnough p h i d).2
  have y := Nat.two_pow_pos (exponent p q i d)
  have f : lag q d+2^(exponent p q i d)≠0 := by omega
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt f).mpr (by rw [Nat.pow_succ];omega)))
    ((Nat.le_log2 f).mpr (by omega))

theorem phase (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v) (i : Nat)
    (a : d<8) : epoch p (date p q i d)%8=d ∧ epoch p (date p q i d)/8=slot p q i := by
  rw [scheduled p h,exponent]
  omega

theorem visible (p : CTS.Program) (h : q+(Queue.body w+1)=scale k v)
    (g : i<span p q) (a : d<8) :
    signal p ((Queue.code p).row w) (date p q i d)=picture p k v i d := by
  have x := (phase p h i a).2
  rw [signal,path,x,address g]
  change (Queue.panel p).after ((Queue.code p).row w)
    (lag q d+2^(exponent p q i d)) (TrackPairRead.Serial.offset (Queue.panel p) i)=_
  have c : (Queue.panel p).tap (exponent p q i d)<TrackPairRead.Serial.offset (Queue.panel p) i := by
    have f := deep (Queue.panel p) (exponent p q i d)
    have g := (deepEnough p h i d).1
    unfold TrackPairRead.Serial.offset;omega
  have b : Queue.launch 0 w+q=Queue.launch (3*k) v := by
    rw [Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_comm,launch];exact h
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,(Queue.panel p).clock,
    ←Nat.add_assoc,((Queue.panel p).cell _ _).2 _ c,lag,Digits.decoded h,←Nat.add_assoc,b]
  unfold picture
  dsimp only
  rw [Queue.Panel.deck,(Queue.panel p).clock,Nat.pow_mul]

theorem later {s t : Nat} (x : epoch p s<epoch p t) : s<t := by
  apply Nat.lt_of_not_ge
  intro y
  have g : t/period p≤s/period p :=
    (Nat.le_div_iff_mul_le (positive p)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) y)
  unfold epoch at x
  by_cases d : t/period p=0
  · have h := Nat.log2_le_self (t/period p);omega
  have b := (Nat.le_log2 d).mp (Nat.le_refl _)
  exact Nat.not_lt_of_le ((Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero d) g))).mpr (Nat.le_trans b g)) x

end Rule30.TrackLyric.West.Slots
