import Rule30.QueueVetoRewriteTiming

/-! A permanently quiet reference carrying the header 101000.
One moving tick compensates for the parity of its approach. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Watched.Control.Motion.Vault (Ray.walk)

def anchor := lay (-3) 9 5

theorem calm : Off anchor (-3) := silent (k:=4) (by decide +kernel) (-3)

theorem crown (d : Int) : Top (lay (d-1) 9 5) d 5 := by
  intro i
  rw [←Queue.Tower.Sentry.Canal.upper]
  congr 1
  omega

theorem top : Top anchor (-2) 5 := crown (-2)

theorem bounded {x : Row} {d : Int} (h : Top x d 5) (i : Int) (l : d+2<i) :
    x i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=d+↑j := ⟨(i-d).toNat,by omega⟩
  rw [h]
  apply Nat.testBit_lt_two_pow
  have g : 3≤j := by omega
  exact Nat.lt_of_lt_of_le (by decide : 5<2^3) (Nat.pow_le_pow_right (by decide) g)

theorem fixed : ∀ i≥(-2:Int),frame anchor 2 i=anchor i :=
  top.returns (k:=0) (by decide +kernel)

theorem changes (j : Nat) : 2*2^j%13≠0 := by
  rw [←Nat.pow_succ']
  exact Generated.nonzero _

def ref : Clock where
  x := anchor
  P := 2
  E := 0
  d := -2
  B j := Copper.locate anchor (-2) (-3) (2*2^j)
  H := fixed
  L j := Copper.found (lower (-3) 9 5) (by decide) (changes j)

variable (n : Nat)

def distance := ref.distance (rank n)
def delay := 33+distance n
def entry := date n-delay n
def parity := entry n%2
def guide := frame anchor (parity n)
def roof : Int := -2-↑(entry n)
def ray : Int := 31-↑(date n)

theorem offset : ref.tap (rank n) = -2-↑(distance n) := rfl

theorem late : delay n≤date n := by
  have a := (Odometer.first_spec (ref.delta (rank n)) (ref.B (rank n))).1
  change distance n≤ref.B (rank n) at a
  simp only [ref] at a
  rw [←show stride n=2*2^rank n from rfl] at a
  have z : Copper.locate anchor (-2) (-3) (stride n)≤
      ((-2:Int)-Copper.bottom (-3) (stride n)).toNat := (Odometer.first_spec ..).1
  have h : 0<stride n := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have u := budget n
  unfold delay
  unfold Copper.bottom at z
  omega

theorem sum : entry n+delay n=date n := Nat.sub_add_cancel (late n)

theorem position : ref.tap (rank n)=ray n+↑(entry n) := by
  have := sum n
  unfold delay at this
  rw [offset,ray]
  omega

theorem enough : 33≤date n := by
  have := late n
  unfold delay at this
  omega

theorem summit : roof n+↑(date n) = -2+↑(delay n) := by
  have := sum n
  unfold roof
  omega

theorem strict : ray n<roof n := by
  have l : ref.tap (rank n)<ref.tap 0 := ref.decreasing (by unfold rank;omega)
  rw [position] at l
  have m : ref.tap 0 = -2-↑(ref.distance 0) := rfl
  unfold roof
  omega

theorem guideBlank (i : Int) (l : 0<i) : guide n i=false := by
  cases Nat.mod_two_eq_zero_or_one (entry n) with
  | inl h =>
    rw [guide,parity,h,Ruler.origin]
    exact bounded top _ (by omega)
  | inr h =>
    rw [guide,parity,h,frame,run,step,run,bounded top _ (by omega),
      bounded top _ (by omega),bounded top _ (by omega)]
    rfl

theorem guideTop : Top (guide n) (-2) (Ray.walk 5 (entry n)) := by
  have u (m : Nat) : Ray.walk 5 m=Ray.walk 5 (m%2) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Ray.walk,ih]
      by_cases h : m%2=0
      · rw [h,show (m+1)%2=1 by omega]
        rfl
      rw [show m%2=1 by omega,show (m+1)%2=0 by omega]
      rfl
  rw [u]
  exact top.run (parity n)

end Rule30.QueueVeto.Rewrite
