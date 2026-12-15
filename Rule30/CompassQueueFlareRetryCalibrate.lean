import Rule30.CompassQueueFlareRetryHold

/-! The period-137 steering plate supplies the required mismatch
at every dyadic offset. No western preparation is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Quick.Seven.Library.Steer (base wall Present)
open Ruler (frame)
open Fast (Clock)

def shift (r : Int) : Int :=
  if base (-53+r)≠base (-53) then -53 else
  if base (-52+r)≠base (-52) then -52 else
  if base (-51+r)≠base (-51) then -51 else
  if base (-50+r)≠base (-50) then -50 else
  if base (-49+r)≠base (-49) then -49 else
  if base (-48+r)≠base (-48) then -48 else -47

theorem bound (r : Int) : shift r<0 := by
  unfold shift
  repeat' first | split | omega

theorem check : ∀ j : Fin 137,j.val≠0 →
    base (shift ↑j.val+↑j.val)≠base (shift ↑j.val) := by decide +kernel

theorem odd (j : Nat) : ((-24)*(↑(2^j:Nat):Int))%137≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

def inspect (t : Nat) := shift ((-24*↑t)%137)-137*↑t

theorem deep (t : Nat) : inspect t+2*↑t<0 := by
  have h := bound ((-24*↑t)%137)
  unfold inspect
  omega

theorem changed {x : Row} (h : Present x 0 true) (j : Nat) :
    let t := 2^j
    frame x t (inspect t)≠x (inspect t) := by
  let t := 2^j
  let r := (-24*↑t:Int)%137
  let k : Fin 137 := ⟨r.toNat,by unfold r;omega⟩
  have u : (↑k.val:Int)=r := by dsimp [k,r];omega
  have z : k.val≠0 := by have f := odd j;change r≠0 at f;omega
  have d := check k z
  rw [u] at d
  have g := deep t
  have b : 0≤(↑t:Int) := Int.ofNat_nonneg _
  change frame x t (inspect t)≠x (inspect t)
  rw [frame,h.shield _ _ (by omega),h.below _ (by omega),wall,wall,Int.sub_zero]
  unfold base at d ⊢
  rw [show (inspect t+↑t-(0+25*↑t))%137=(shift r+r)%137 by unfold inspect r;omega,
      show inspect t%137=shift r%137 by unfold inspect r;omega]
  exact d

variable (a b : Bool)

def clock : Clock where
  x := start a b
  d := 77
  P := 2
  E := launch 0 (input a b)
  H := (upper a b).returns (k:=35) (by cases a <;> cases b <;> decide)
  B j := (77-inspect (2^(1+j))).toNat
  L j := by
    have s := deep (2^(1+j))
    have b : 0≤(↑(2^(1+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show 77-↑(77-inspect (2^(1+j))).toNat=inspect (2^(1+j)) by omega]
    exact changed (prepared _) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
