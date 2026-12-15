import Rule30.DoubleLiveCycleRing
import Rule30.DoubleBase

/-!
Time a moving transfer window to meet the end of the two live
countdowns. The same right preparation is used whether or not the
source will continue. The index is chosen only to allow a
nonnegative number of warm-up ticks.
-/
namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass.Growth.Counter
open Rotor.Front.Pair.Compass.Switch (Strip)
open Ruler (frame add same)
open Double.Live
open Double (power power_sweep)

def width (n : Nat) := (-(layout n).aux 0).toNat
def origin (n : Nat) := (1:Int)+↑(width n)
def index (n d : Nat) := d/(layout n).period 0
def prior (n d : Nat) := Stop.time (layout n) 0 (start n (index n d))-d
def payload (n d : Nat) := power (prior n d) (2^width n)

theorem aux (n : Nat) : (layout n).aux 0= -↑(width n) := by
  let q := layout n
  have b := (q.d.tape.deeper 1).room
  have h : q.aux 0<0 := by
    change (0:Int)-↑(q.d.tape.e.distance (q.d.tape.i+1))<0
    change 5≤q.d.tape.e.distance (q.d.tape.i+1) at b
    omega
  unfold width
  change (layout n).aux 0<0 at h
  omega

theorem synchronized (n d : Nat) :
    prior n d+d=Stop.time (layout n) 0 (start n (index n d)) := by
  let q := layout n
  have z : 0<q.period 0 := Nat.lt_trans (q.bounds 0).1
    (Nat.lt_of_le_of_lt (q.bounds 0).2.1 (q.bounds 0).2.2)
  have e : d<q.period 0*(index n d+1) := by
    have a := Nat.mod_add_div d (q.period 0)
    have b := Nat.mod_lt d z
    rw [Nat.mul_succ]
    change d<q.period 0*(d/q.period 0)+q.period 0
    omega
  have u : index n d+1≤Stop.launch 0 (index n d) true := by
    simp [Stop.launch];omega
  have v := Nat.mul_le_mul_left (q.period 0) u
  apply Nat.sub_add_cancel
  change d≤q.period 0*Stop.launch 0 (index n d) true+q.start 0
  omega

theorem wired {x : Row} (n d : Nat)
    (h : Strip x 1 (payload n d)) :
    Ring n (start n (index n d)) (run x d) (origin n+↑d) := by
  have base : Strip Rule30.Counter.one (-↑(width n)) (2^width n) := by
    intro k
    rw [Rule30.Counter.one,Nat.testBit_two_pow]
    exact decide_eq_decide.mpr (by omega)
  have hi (i : Int) (g : (layout n).aux 0≤i) :
      view x (origin n) i=frame Rule30.Counter.one (prior n d) i := by
    rw [aux] at g
    obtain ⟨k,rfl⟩ : ∃ k : Nat, i= -↑(width n)+↑k := ⟨(i+↑(width n)).toNat,by omega⟩
    rw [view,origin,show (1:Int)+↑(width n)+(-↑(width n)+↑k)=1+↑k by omega,
      h,payload,power_sweep]
    exact (base.after _ _).symm
  refine ⟨valid_start n _,?_⟩
  intro i g
  have e := same hi d i g
  rw [← add,synchronized] at e
  change run (PhaseReader.atSite x (origin n)) d (i+↑d)=_ at e
  rw [PhaseReader.shift,show origin n+(i+↑d)=origin n+↑d+i by omega] at e
  exact e

def delay (i j : Nat) := 64*Transfer.last i j+59

def job (i j : Nat) : Job :=
  {Transfer.build i j with word := payload (i+j) (delay i j)}

def load (v : List Bool) := job (v.count true) (v.count false)
def encoder := encoding load
def install (i j : Nat) := encoder.row (Transfer.input i j)

theorem prepared (i j : Nat) :
    install i j=seed (Transfer.first i j) (Transfer.second i j) (payload (i+j) (delay i j)) := by
  rw [install,encoder,encoded]
  simp [load,Transfer.input,List.count_replicate,job,Transfer.build]

theorem incoming (i j : Nat) :
    Fits (install i j) (Transfer.first i j) (Transfer.second i j) := by
  rw [prepared]
  exact fits_seed _ _ _

theorem waiting (i j : Nat) :
    Ring (i+j) (start (i+j) (index (i+j) (delay i j)))
      (run (install i j) (delay i j)) (origin (i+j)+↑(delay i j)) := by
  apply wired
  rw [prepared]
  exact seed_right _ _ _

theorem fires (i j t : Nat) : (detector false).fires (run (install i j) t) ↔
    t=delay i j ∧ (i+j)%2=0 := by
  rw [(incoming i j).event,← (Transfer.initial i j).event,Transfer.alarm_at];rfl

end Rule30.Two.LiveCycle
