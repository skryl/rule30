import Rule30.CompassQueueFlareBeaconRead
import Rule30.CompassQueueFlareBeaconRelay

/-! Align either high ray at a distant sender with the same six
neighbors and same lower wall on arrival. The inverse strip in
this construction depends on the complete high ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon.West
open Fast (Clock Top)
open Prefix (alarm)
open Center.Reverse (word tail)

variable (k m : Nat) (b : Bool)

def station := 3*ticks k+m+1
def pin := gate (station k m)
def origin := pin k m-↑(ticks k)
def start := pin k m-32*↑(ticks k)-((18-71*↑(ticks k)-47)%143)
def finish := ticks k+(15+26*station k m)

def field : Row := fun i =>
  if i<pin k m then bit (18+(i-pin k m)) else (final b).testBit (i-pin k m).toNat

def launchRow := Back.prepare (field k m b) (pin k m+25) (ticks k)

theorem base : Base (field k m b) (pin k m) 18 := by
  intro i l;rw [field,if_pos l]

theorem here : Top (field k m b) (pin k m) (final b) := by
  intro i
  rw [field,if_neg (by omega),show (pin k m+↑i-pin k m).toNat=i by omega]

theorem clear (i : Int) (l : pin k m+25≤i) : field k m b i=false := by
  rw [field,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show final b<2^25 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem arrival : run (launchRow k m b) (ticks k)=field k m b :=
  (Back.earlier (clear k m b) _).1

theorem ready : Relay.Ready (field k m b) (station k m) := by
  refine ⟨base k m b,?_⟩
  change word (field k m b) (pin k m+1) 6=2
  rw [←tail,Rounds.packed (here k m b)]
  cases b <;> rfl

theorem data : field k m b (pin k m)=b := by
  rw [field,if_neg (by omega),Int.sub_self]
  cases b <;> rfl

theorem common (i : Int) (l : i<pin k m+8) (e : i≠pin k m) :
    field k m b i=field k m false i := by
  rw [field,field]
  split
  · rfl
  have h : ∀ j : Fin 7,(final b).testBit (j.val+1)=(final false).testBit (j.val+1) := by
    cases b <;> decide +kernel
  have f := h ⟨(i-pin k m-1).toNat,by omega⟩
  dsimp only at f
  rwa [show (i-pin k m-1).toNat+1=(i-pin k m).toNat by omega] at f

theorem highRay : Top (launchRow k m b) (origin k m) (high b) := by
  apply Rejoin.rewind (t:=ticks k) (d:=origin k m+26)
  · intro i l
    exact (Back.earlier (clear k m b) (ticks k)).2 _ (by unfold origin at l;omega)
  rw [arrived]
  apply Rejoin.moving (i:=pin k m) _ (by unfold origin;omega)
  rw [arrival]
  exact here k m b

theorem wall : Base (launchRow k m b) (start k m) 47 := by
  have h : Base (run (launchRow k m b) (ticks k)) (pin k m) 18 := by
    rw [arrival];exact base k m b
  intro i l
  unfold start at l ⊢
  rw [Back.past h _ (by omega)]
  apply same
  omega

theorem behind : start k m≤origin k m := by unfold start origin;omega

theorem preguard (u : Nat) (l : u<ticks k) : ¬lit (run (launchRow k m b) u) := by
  have h : Base (run (run (launchRow k m b) u) (ticks k-u)) (pin k m) 18 := by
    rw [←run_add,Nat.add_sub_of_le (by omega),arrival]
    exact base k m b
  apply (Back.past h).quiet <;> unfold pin gate station <;> omega

theorem positive : first (launchRow k m true) (finish k m) := by
  apply first.shift _ (preguard k m true)
  rw [arrival]
  exact Relay.send (ready k m true) (by unfold station;omega) (data k m true)

theorem negative : ¬rings (launchRow k m false) := by
  rintro ⟨s,h⟩
  by_cases l : s<ticks k
  · exact preguard k m false s l h
  rw [show s=ticks k+(s-ticks k) by omega,run_add,arrival] at h
  exact Relay.quiet (ready k m false) (by unfold station;omega) (data k m false) ⟨_,h⟩

theorem verdict : Prefix.alarm.eventually (launchRow k m b) ↔ b=true := by
  rw [Prefix.hears]
  cases b
  · exact iff_of_false (negative k m) (by decide)
  exact iff_of_true (positive k m).rings rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon.West
