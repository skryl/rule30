import Rule30.DoubleRelayBobbinTrackRetryRailDoubleAlarm
import Rule30.DoubleRelayBobbinTrackRetrySparseSingleStation

/-! Find the next decision ray by comparing two physical readings
on each candidate. There is no tap address in the probe or its clock.
One half-period later the bit at the sought ray must change, and every
ray strictly east of it must agree. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def first (k i e : Nat) := block p k + e % unit p (i+1)
def second (k i e : Nat) := first p k i e + unit p i

def probe (C : Column) (k i e : Nat) : Option Bool :=
  if i<k then
    let b := C (first p k i e)
    if b=C (second p k i e) then none else some b
  else none

theorem inside {i k : Nat} (l : i<k) (e : Nat) :
    block p k≤first p k i e ∧ first p k i e<second p k i e ∧
      second p k i e<block p (k+1) := by
  have m : unit p (i+1)≤unit p k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)
  have n : unit p i≤unit p k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l))
  have := (scale p k).2
  have := grows p k
  have := Nat.mod_lt e (unit_pos p (i+1))
  have := unit_pos p i
  unfold second first
  omega

theorem local_pair {i k e : Nat} {C F : Column}
    (h : ∀t,block p k≤t → t<block p (k+1) → C t=F t) :
    probe p C k i e=probe p F k i e := by
  by_cases b : i<k
  · obtain ⟨l,a,r⟩ := inside p b e
    simp only [probe,h _ l (by omega),h _ (Nat.le_of_lt (Nat.lt_of_le_of_lt l a)) r]
  simp [probe,b]

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X

theorem discrepancy (i t : Nat) :
    Rightmost (Ruler.frame X (t+unit p i)) (Ruler.frame X t) ((Q).tap i) := by
  rw [Nat.add_comm,Ruler.add]
  apply Ruler.front
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,unit,(Q).offset]
  rw [←Nat.mul_one (2^i)]
  refine ⟨?_,fun _ h => (Q).periodic _ _ _ _ h⟩
  rw [(Q).stride]
  cases (Q).stream (Queue.launch 0 w) ((Q).tap i) <;> decide

theorem viewed {k t : Nat} (a : block p k≤t) (b : t<block p (k+1)) :
    F t=Ruler.frame X t (-↑k) := by
  rw [record,site,at_block p a b,Ruler.frame,show (↑t:Int)-↑k= -↑k+↑t by omega]

theorem searching {k i : Nat} (l : k<D i) (e : Nat) : probe p F k i e=none := by
  by_cases u : i<k
  · obtain ⟨a,b,c⟩ := inside p u e
    have y := Queue.Diagonal.position p i
    have g := (discrepancy p w i (first p k i e)).2 (-↑k) (by omega)
    have h : F (first p k i e)=F (second p k i e) := by
      rw [viewed p w a (by omega),viewed p w (by omega) c]
      exact g.symm
    simp [probe,h]
  simp [probe,u]

theorem found (i e : Nat) : probe p F (D i) i e=some (raw p F i 0 e) := by
  have u := (Queue.Diagonal.budget p i).1
  obtain ⟨a,b,c⟩ := inside p u e
  have g := (discrepancy p w i (first p (D i) i e)).1
  have h : F (first p (D i) i e)≠F (second p (D i) i e) := by
    rw [viewed p w a (by omega),viewed p w (by omega) c,Queue.Diagonal.position]
    exact Ne.symm g
  simp only [probe,if_pos u,if_neg h]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
