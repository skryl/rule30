import Rule30.MovingReelDuoSource

/-!
On the later right-moving characteristic, six steps of the Dual
clock toggle the observed bit. A multiple of twelve clocks preceding
them leaves room for the earlier arm.
-/
namespace Rule30.MovingReel.Duo
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Select (spin)
open Rotor.Front.Pair.Compass.Queue.Flare (same bit)

def slotAt (j n : Nat) := 2+12*((j+10)/12)+6*n
def seed (m j : Nat) (b : Bool) := Dual.board (slotAt j m) (j+1) (!b)
def when (j k : Nat) := Dual.change (slotAt j k)
def whereAt (m j k : Nat) := Dual.right (slotAt j m)+↑(when j k)
def lateBit (m j : Nat) (b : Bool) (k : Nat) :=
  run (seed m j b) (when j k) (whereAt m j k)

theorem room (m j : Nat) : j+1≤slotAt j m := by unfold slotAt;omega

theorem period (p n : Nat) :
    Dual.change (p+12*n)%143=Dual.change p%143 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p+12*(n+1)=p+12*n+12 by omega,←ih]
    unfold Dual.change Dual.clock
    rw [Nat.pow_add,show 2^12=4096 by decide]
    omega

theorem code (j n : Nat) :
    ((when j n:Int)%143)=if spin false n then 110 else 0 := by
  rw [Select.parity]
  by_cases a : n%2=1
  · rw [decide_eq_true a,Bool.false_xor,if_pos rfl]
    have e := period 8 ((j+10)/12+n/2)
    rw [show 8+12*((j+10)/12+n/2)=slotAt j n by unfold slotAt;omega,
      show Dual.change 8%143=110 by decide] at e
    unfold when;omega
  rw [decide_eq_false a,Bool.false_xor,if_neg (by decide)]
  have e := period 2 ((j+10)/12+n/2)
  rw [show 2+12*((j+10)/12+n/2)=slotAt j n by unfold slotAt;omega,
    show Dual.change 2%143=0 by decide] at e
  unfold when;omega

theorem table (m j k : Nat) :
    (ether (whereAt m j k) ^^ ether (Dual.right (slotAt j m)))=spin false k := by
  have a := code j m
  have b := code j k
  have f (x y : Int) (h : ((when j m:Int)%143)=x) (l : ((when j k:Int)%143)=y) :
      (ether (whereAt m j k) ^^ ether (Dual.right (slotAt j m)))=
      (bit (25-x+y) ^^ bit (25-x)) := by
    unfold ether whereAt Dual.right
    unfold when at *
    rw [same (j:=25-x+y) (by omega),same (i:=12+(13-↑(Dual.change (slotAt j m))))
      (j:=25-x) (by omega)]
  rw [f _ _ a b]
  cases spin false m <;> cases spin false k <;> decide +kernel

theorem output (j m : Nat) : Dual.out (Dual.phase (slotAt j m))=spin false m := by
  have d := Dual.arrived (slotAt j m)
  have f := Dual.literal (slotAt j m) (when j m)
  rw [show Dual.right (slotAt j m)+↑(when j m)=13 by unfold Dual.right when;omega,
    when,d,Dual.wall] at f
  rw [f,←table m j m,show whereAt m j m=13 by unfold whereAt when Dual.right;omega]

theorem active {m j : Nat} {b : Bool} (a : spin b j=true) :
    Dual.Continues (slotAt j m) (j+1) (!b) := .inr ((Bead.polarity _ _).trans a)

theorem carries {j : Nat} {b : Bool} (a : spin b j=true) {m k : Nat} (l : k≤m) :
    lateBit m j b k=spin false k := by
  have h : when j k≤Dual.change (slotAt j m) := by
    have g := Dual.order (show slotAt j k≤slotAt j m by unfold slotAt;omega)
    unfold when Dual.change
    omega
  have p : whereAt m j k≤17 := by unfold whereAt Dual.right;omega
  rw [lateBit,seed,Dual.below (active a) h p,whereAt,Dual.literal,when,Dual.wall]
  exact table m j k

end Rule30.MovingReel.Duo
