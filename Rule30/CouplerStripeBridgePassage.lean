import Rule30.CouplerStripeForgeResult
import Rule30.RawCounter

/-! Two adjacent strands on the eastward light rays from contact
receive every counter tap in strict order. Each write immediately
enters another physical XOR two strands farther west. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def tick (k : Nat) := (Counter.tap k-1)/2
def lane (k : Nat) := (Counter.tap k-1)%2
def atSite (k : Nat) : Int := ↑(tick k)+2+↑(lane k)
def before (y : Row) (k : Nat) := run y (tick k) (atSite k)
def pin (y : Row) (k : Nat) := run y (tick k) (atSite k+2)
def result (y : Row) (k : Nat) := run y (tick k+1) (atSite k+1)
def next (y : Row) (k : Nat) := run y (tick k+1) (atSite k-1)
def echo (y : Row) (k : Nat) := run y (tick k+2) (atSite k)

def Pass (y : Row) (k : Nat) :=
  run y (tick k) (atSite k+1)=false ∧ result y k=(before y k ^^ pin y k) ∧
  run y (tick k+1) (atSite k)=false ∧ echo y k=(next y k ^^ result y k)

theorem firstTwo : Counter.tap 0=3 ∧ Counter.tap 1=8 := by decide +kernel

theorem geometry (k : Nat) :
    lane k≤1 ∧ Counter.tap k=2*tick k+lane k+1 ∧
    atSite k=3-↑(tick k)+(↑(Counter.tap k)-2) := by
  have e : 3≤Counter.tap k := by
    by_cases p : k=0
    · rw [p,firstTwo.1];omega
    have := Counter.increasing (show 0<k by omega)
    have g := firstTwo
    omega
  unfold tick lane atSite
  unfold tick lane
  omega

theorem order {i j : Nat} (l : i<j) : tick i+1≤tick j := by
  have g := Counter.increasing l
  have p := geometry i
  have q := geometry j
  by_cases e : Counter.tap i+1=Counter.tap j
  · let s := Counter.ready j
    have h (t : Nat) (r : s≤t) : Counter.read t (Counter.tap i)=false := by
      rw [Counter.read_eq,show (↑(Counter.tap i):Int)=↑(Counter.tap j)-1 by omega]
      exact (Counter.clock j).guard r
    have c := Counter.flip i s (Counter.ready_mono (Nat.le_of_lt l))
    rw [h _ (Nat.le_add_right _ _),h _ (Nat.le_refl _)] at c
    contradiction
  omega

theorem later {k : Nat} (l : 3≤k) (r : Fin 8) : finish r<tick k := by
  have a := far l
  have b := intervals r
  have c := geometry k
  omega

theorem uses {y : Row} {k : Nat}
    (h : run y (tick k) (atSite k+1)=false)
    (g : run y (tick k+1) (atSite k)=false) : Pass y k := by
  refine ⟨h,?_,g,?_⟩
  · rw [result,run,step,Int.add_sub_cancel,show atSite k+1+1=atSite k+2 by omega,h]
    rfl
  rw [echo,run,step,g]
  rfl

end Rule30.WriteChain.Bridge
