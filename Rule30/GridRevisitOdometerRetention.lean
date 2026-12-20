import Rule30.GridRevisitOdometerRead

/-!
The generated pulse need not preserve the idle clock. Nevertheless
the entire finite array of covered taps retains the initial count
information for every later tick. Counts that differ by 2^i still
disagree at tap i. No read or rewrite is performed by the installer.
-/
namespace Rule30.Grid.Revisit.Meter.Board
open HiddenTile
open Ruler (frame)
open Fir (view)
open Quart (Job State)
open Quart.Finite (legal)
open Ruler.Tapped.Flow (Digital)

variable {a b : Nat} {qs : List Job} {w : Bits} {s : State} {i : Int}

theorem fieldSame (a b : Nat) (w : Bits) (l : i<0)
    (h : place w-↑(1425+714*w.length:Nat)≤i) : field a w i=field b w i := by
  rw [field,field,Quart.Raw.unpack,Quart.Raw.unpack]
  apply Holly.Home.batchSame Quart.Raw.spins Quart.Raw.safe l
  intro v j c
  change i+19*↑(3:Nat)≤v at j
  apply Holly.Home.loadSame Quart.Raw.next c
  intro r d _
  rw [show Holly.cost Quart.Raw.next=18 by decide] at d
  rw [Quart.send,Quart.send,Holly.Home.Launch,Holly.Home.Launch]
  apply Holly.Home.batchSame Holly.Home.send Holly.Home.outgoing
  · assumption
  intro t p _
  change r+19*↑(25:Nat)≤t at p
  rw [Holly.Home.cold,Holly.Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro m q _
    rw [view,view,Quart.lower,Quart.lower]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro u e _
      rw [view,view,Quart.beam,Quart.beam]
      unfold Quart.atRay
      rw [Pace.length]
      unfold place at h
      rw [if_neg (by omega),if_neg (by omega)]
    rfl
  rfl

theorem installSame (p : legal s qs) (a b : Nat) (w : Bits)
    (l : i<0) (h : place w-↑(start qs w)≤i) :
    install (field a w) qs i=install (field b w) qs i := by
  induction qs generalizing i s with
  | nil => exact fieldSame a b w l (by unfold start at h;rw [elapsed] at h;omega)
  | cons q qs ih =>
    rw [install,install]
    apply Quart.Raw.same p.1 l
    intro k u v
    apply ih p.2 v
    unfold start at *
    rw [elapsed] at h
    omega

theorem sameEast (h : legal s qs) (a b : Nat) (w : Bits) (l : 0≤i) :
    meter (ideal a qs w s) qs w i=meter (ideal b qs w s) qs w i := by
  rw [meter,meter,view,view]
  apply light_cone
  intro j u _
  rw [ideal,ideal,Quart.Raw.seed,Quart.Raw.seed]
  split
  · exact installSame h a b w (by assumption) (by omega)
  rfl

def idealMeter (a : Nat) (qs : List Job) (w : Bits) (s : State) :=
  meter (ideal a qs w s) qs w

theorem difference (h : legal s qs) (a : Nat) (w : Bits) (k : Nat) :
    Rightmost (idealMeter (a+2^k) qs w s) (idealMeter a qs w s) (tap k) := by
  have p := (digit k).shift (17*a)
  rw [←Nat.mul_add] at p
  have q := (ready h a w).register
  have z := (ready h (a+2^k) w).register
  constructor
  · rw [idealMeter,idealMeter,z _ (western k),q _ (western k)]
    exact p.1
  intro j l
  by_cases e : j<0
  · rw [idealMeter,idealMeter,z _ e,q _ e]
    exact p.2 j l
  exact sameEast h _ _ w (by omega)

theorem retained (h : legal s qs) (a : Nat) (w : Bits) (k t : Nat)
    (l : floor a w≤tap k) :
    Rightmost (frame (reading (a+2^k) qs w s) t) (frame (reading a qs w s) t) (tap k) := by
  have p := Ruler.front (difference h a w k) t
  have u : floor (a+2^k) w≤tap k := by
    unfold floor at *
    rw [Int.natCast_add]
    have z : 0≤(↑(2^k:Nat):Int) := Int.ofNat_nonneg _
    omega
  constructor
  · rw [reaches _ _ _ _ _ _ u,reaches _ _ _ _ _ _ l]
    exact p.1
  intro j hi
  rw [reaches _ _ _ _ _ _ (by omega),reaches _ _ _ _ _ _ (by omega)]
  exact p.2 j hi

theorem idealDigital (h : legal s qs) (a : Nat) (w : Bits) (t : Nat) :
    Digital (fun v k => frame (idealMeter (a+v) qs w s) t (tap k)) := by
  intro k v
  dsimp only
  rw [←Nat.add_assoc]
  exact (by decide : ∀b c : Bool,b≠c → b=(!c)) _ _
    (Ruler.front (difference h (a+v) w k) t).1

theorem everyWord (h : legal s qs) (w : Bits) (m t : Nat) (data : Nat → Bool) :
    ∃v, v<2^m ∧ ∀k,k<m → frame (reading (2^m+v) qs w s) t (tap k)=data k := by
  obtain ⟨v,g,p⟩ := Transit.Lag.assign (idealDigital h (2^m) w t) m data
  refine ⟨v,g,fun k l => ?_⟩
  have e : 2^k≤2^m := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l)
  have z := bound k
  rw [reaches _ _ _ _ _ _ (by unfold floor;unfold leading at z;omega)]
  simpa only [idealMeter,Nat.mul_zero,Nat.add_zero] using p 0 k l

end Rule30.Grid.Revisit.Meter.Board
