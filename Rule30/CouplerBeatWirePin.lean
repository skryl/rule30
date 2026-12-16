import Rule30.CouplerBeatWireVeto

/-! Unbounded travel delays from a single initial complement in the
periodic clock. These encode distance, with no simulated source. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def startAt (a : Int) (n : Nat) := a+80*(n:Int)
def pin (a : Int) (n : Nat) : Row := write (clock a 0) (startAt a n) false

theorem pinReady (a : Int) (n : Nat) : Ready (pin a n) (startAt a n) := by
  apply writeReady
  intro i _
  rw [clock]
  exact same (by unfold startAt;omega)

theorem pinOnly (a : Int) (n : Nat) :
    pin a n (startAt a n+3)≠clock a 0 (startAt a n+3) ∧
      ∀i,i≠startAt a n+3 → pin a n i=clock a 0 i := by
  constructor
  · rw [pin,write,if_pos rfl,clock,same (p:=3) (by unfold startAt;omega)]
    decide +kernel
  intro i d
  rw [pin,write,if_neg d]

theorem pinLow (a : Int) (n : Nat) : FirstLow (pin a n) a (25*n) := by
  have e : FirstLow (pin a n) (startAt a n) 0 :=
    ⟨by simp [Low,run,pin,write],fun j d => by omega⟩
  have r := transfer (pinReady a n) e n
  rwa [show startAt a n-80*(n:Int)=a by unfold startAt;omega,Nat.zero_add] at r

theorem pinTime (a : Int) (n : Nat) : FirstPair (pin a n) (a-1) (200*n+8) := by
  have s : Ready (pin a n) a := by
    have q := aligned (pinReady a n) n
    rwa [show startAt a n-80*(n:Int)=a by unfold startAt;omega] at q
  rw [show 200*n+8=8*(25*n+1) by omega]
  exact timed s (pinLow a n)

theorem late (a : Int) (bound : Nat) : ∃x : Row,Ready x a ∧
    (∀i≤a+(bound:Int),x i=clock a 0 i) ∧
    (∃t,bound<t ∧ FirstPair x (a-1) t) ∧ (∀t,¬Pair (clock a 0) (a-1) t) := by
  refine ⟨pin a bound,?_,?_,⟨200*bound+8,by omega,pinTime a bound⟩,silent a⟩
  · have q := aligned (pinReady a bound) bound
    rwa [show startAt a bound-80*(bound:Int)=a by unfold startAt;omega] at q
  intro i d
  exact (pinOnly a bound).2 _ (by unfold startAt;omega)

end Rule30.Coupler.Beat
