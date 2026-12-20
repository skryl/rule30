import Rule30.HiddenFollowCountdownAlarm
import Rule30.HiddenSparkLaunch

/-!
The two HiddenSpark inputs now drive the phase-34 system.
A and B occupy disjoint cells. When either is false the entire
output clock is undisturbed forever. With both high the first
phase-34 pulse arrives at tick 1033.
-/
namespace Rule30.HiddenFollow.Phase.Countdown.Spark
open HiddenTile
open HiddenTile.Relay (labels)
open HiddenTile.Fir (view)
open Packet (Has evolve)
open Ruler (frame)

set_option exponentiation.threshold 3000
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def advance (a t : Nat) := tick (2^1193*(clock false t%4)+a)%2^1193
def plate := advance (advance Bridge.link 49) 50
def layer : Nat → Nat
  | 0 => plate
  | t+1 => advance (layer t) t
def east (a b : Bool) := HiddenSpark.seed (fun _ => false) a b
def upper (a b : Bool) := (tile false*((2^936-1)/(2^26-1))) ^^^ HiddenSpark.flips a b
def full := Plan.Packed.join 1 1193 plate (upper true true)

def On (x : Row) (j : Int) (a b : Bool) :=
  Strip x j 1193 plate ∧ ∀ i : Int, 0≤i → x (j+1193+i)=east a b i

theorem quiet_check : layer 34=plate ∧
    ∀ i : Fin 34,layer i.val<2^1193 ∧ eff (layer i.val)=pair (5+i.val) := by
  decide +kernel

theorem hot_check : clear 1033 5 full=true ∧
    evolve full 1033%2^State.low.width=State.low.code := by decide +kernel

variable {x : Row} {j : Int} {a b : Bool}

theorem period (t : Nat) : layer (34+t)=layer t := by
  induction t with
  | zero => exact quiet_check.1
  | succ t ih =>
    rw [←Nat.add_assoc,layer,layer,ih,advance,advance,clock,clock,show (34+t)%17=t%17 by omega]

theorem layer_ok (t : Nat) : layer t<2^1193 ∧ eff (layer t)=pair (5+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<34
    · exact quiet_check.2 ⟨t,l⟩
    have z := ih (t-34) (by omega)
    rw [←period,Nat.add_sub_of_le (by omega),pair,
      show (5+(t-34))%34=(5+t)%34 by omega] at z
    exact z

theorem On.off (h : On x j a b) (g : (a && b)=false) (t : Nat) :
    Border (frame x t) j (5+t) := by
  have e : ∀i≥(0:Int),view x (j+1193) i=east a b i := h.2
  have f (r : Nat) : Strip (frame x r) (j+1193) 2 (clock false r%4) := by
    intro i l
    have q := Ruler.same e r i (by omega)
    rw [Tap.plane,view,east,HiddenSpark.quiet _ g _ _ (by omega),braid,Relay.labels_eq,
      if_neg (by omega),lane,clock_mod,show ((↑i:Int)%26).toNat=i by omega] at q
    change _=(_%2^2).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact q
  have w : Strip (frame x t) j 1193 (layer t) := by
    induction t with
    | zero => rw [Ruler.origin];exact h.1
    | succ t ih =>
      have z := Pace.join (j:=j+1193) (l:=1193) (by
        rw [show j+1193-↑(1193:Nat)=j by omega];exact ih) (f t) (layer_ok t).1
      rw [show j+1193-↑(1193:Nat)=j by omega] at z
      exact z.next.trim (by decide) rfl
  exact ⟨_,fun i l => w i (by omega),(layer_ok t).2⟩

theorem On.hot (h : On x j true true) : Bridge.Arrival x j 5 State.low 1033 := by
  have l : Has x j 1193 plate := fun i k => (h.1 i k).symm
  have r : Has x (j+↑(1193:Nat)) 936 (upper true true) := by
    have e : ∀i : Fin 936,(tile false*((2^936-1)/(2^26-1))).testBit i.val=
        lane false 0 i.val := by decide +kernel
    intro i k
    rw [show j+↑(1193:Nat)+↑i=j+1193+↑i by omega,h.2 _ (by omega),east,
      HiddenSpark.seed,braid,Relay.labels_eq,if_neg (by omega),HiddenSpark.pulse,if_neg (by omega),
      show (↑i:Int).toNat=i by omega,upper,Nat.testBit_xor,e ⟨i,k⟩]
  have u : Has x j 2129 full := l.append r
  refine ⟨?_,?_,by decide⟩
  · intro t k
    refine ⟨evolve full t,?_,cleared hot_check.1 k⟩
    intro i z
    rw [frame,show j+↑i+↑t=j+↑t+↑i by omega]
    exact (u.after (m:=2) t (by omega) i z).symm
  intro i k
  have z := u.after (m:=State.low.width) 1033 (by decide) i k
  rw [frame,show j+↑i+↑(1033:Nat)=j+↑(1033:Nat)+↑i by omega,←z,←hot_check.2,
    Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and]

end Rule30.HiddenFollow.Phase.Countdown.Spark
