import Rule30.DoubleRelayBobbinTrackRetryRailEcho

/-! Complete raw access to each tap, at any phase, during one
calendar block. The phase is selected by elapsed time alone.
In particular, the two actual decisions need no bit calibration. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def whenAt (i r t : Nat) := edge p (D i) r + t % unit p (i+1)
def raw (C : Column) (i r t : Nat) := C (whenAt p i r t)

theorem phrase (i t : Nat) : t%unit p (i+1)<unit p (D i) :=
  Nat.lt_of_lt_of_le (Nat.mod_lt t (unit_pos p (i+1)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Queue.Diagonal.budget p i).1))

theorem calendar {i r : Nat} (h : r≤count p (D i)) (t : Nat) :
    block p (D i)≤whenAt p i r t ∧ whenAt p i r t<block p (D i+1) ∧
    site p (whenAt p i r t)=(Q).tap i + ↑(whenAt p i r t) := by
  obtain ⟨l,u⟩ := phase_bounds p h (phrase p i t)
  have b := Queue.Diagonal.position p i
  exact ⟨l,u,by rw [site,whenAt,at_block p l u];omega⟩

theorem next_phase (i t v : Nat) {r u : Nat} (h : r<u) :
    whenAt p i r t<whenAt p i u v := advance p h (phrase p i t)

theorem next_tap {i j r : Nat} (h : r≤count p (D i)) (l : i<j) (t u v : Nat) :
    whenAt p i r t<whenAt p j u v :=
  moves_on p h (phrase p i t) (Queue.Diagonal.rising p l)

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w

theorem reduce (i t : Nat) :
    Ruler.frame X (t%unit p (i+1)) ((Q).tap i)=Ruler.frame X t ((Q).tap i) := by
  let z := unit p (i+1)
  have g : t=z*(t/z)+t%z := (Nat.div_add_mod t z).symm
  conv => rhs; rw [g,Ruler.add]
  symm
  apply Ruler.same (a:=(Q).tap i) _ _ _ (Int.le_refl _)
  intro j e
  unfold z
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,unit,Nat.mul_assoc,(Q).offset]
  exact (Q).periodic _ _ _ _ (Int.lt_of_lt_of_le ((Q).decreasing (Nat.lt_succ_self _)) e)

theorem exposed {i r : Nat} (h : r≤count p (D i)) (t : Nat) :
    raw p (record p X) i r t=Ruler.frame X t ((Q).tap i) := by
  rw [raw,whenAt,echo p w h (phrase p i t),Queue.Diagonal.position,reduce]

def trial (C : Column) (j t : Nat) (r : Channel → Nat) (c : Channel) :=
  raw p C (index j c) (r c) (t+(Q).P*due j c)

def sense (C : Column) (j t : Nat) (r : Channel → Nat) :=
  if trial p C j t r .head then
    if trial p C j t r .late then none else some false
  else some true

def Fits (j : Nat) (r : Channel → Nat) :=
  ∀c,r c≤count p (D (index j c))

theorem physical {j t : Nat} {r : Channel → Nat} {v : Word}
    (a : Fits p j r) (h : Ruler.frame X t=(Q).deck j v) (c : Channel) :
    trial p (record p X) j t r c=name (reference Q j) v.head? c := by
  rw [trial,exposed p w (a c),Ruler.add,h]
  exact immediate ..

theorem verdict {j t : Nat} {r : Channel → Nat} {v : Word}
    (a : Fits p j r) (h : Ruler.frame X t=(Q).deck j v) :
    sense p (record p X) j t r=v.head? := by
  rw [sense,physical p w a h,physical p w a h]
  cases v.head? with
  | none => rfl
  | some b => cases b <;> rfl

theorem actual {n : Nat} {r : Channel → Nat} (a : Fits p (3*n) r) :
    sense p (record p X) (3*n) (elapsed p w n) r=(tape p w n).head? :=
  verdict p w a (arrival p w n)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
