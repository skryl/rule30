import Rule30.DoubleRelayBobbinTrackPostFoldbackThirdLift

/-! One doubling per three ticks. Once the alignment is installed
all subsequent periods retain it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

variable {x : Row} {a p t : Nat}

def period (p t : Nat) := 2^((t+2)/3)*p
def base (a p t : Nat) := a + 16*(period p t-p)

theorem bigger (p t : Nat) : p≤period p t := by
  have l : 0<2^((t+2)/3) := Nat.two_pow_pos _
  simpa using Nat.mul_le_mul_right p l

theorem next (p t : Nat) : period p (t+3)=period (2*p) t := by
  rw [period,period,show (t+3+2)/3=(t+2)/3+1 by omega,Nat.pow_succ,Nat.mul_assoc]

theorem iterate (h : Exterior (run x t) a p) (l : 0<p) (m : 8∣p)
    (w : Live (run x t) ∨ 3∣p) :
    Exterior x (base a p t) (period p t) := by
  induction t using Nat.strongRecOn generalizing a p with
  | ind t ih =>
    match t with
    | 0 => simpa [run,base,period] using h
    | 1 =>
      have v : Exterior x (a+3*p+2) (2*p) := by
        rcases w with g|d
        · exact single h l g
        exact once h l d
      change Exterior x (a+16*(2*p-p)) (2*p)
      exact enlarge v (by omega)
    | 2 =>
      change Exterior x (a+16*(2*p-p)) (2*p)
      exact enlarge (twice h l w) (by omega)
    | n+3 =>
      have f : Exterior (run x n) (a+15*p+6) (2*p) := three h l m w
      have e : Live (run x n) ∨ 3∣2*p := by
        rcases w with g|d
        · exact Or.inl (previousLive (previousLive (previousLive g)))
        exact Or.inr (by omega)
      have z := ih n (by omega) f (by omega) (by omega) e
      rw [base,next]
      apply enlarge z
      have := bigger (2*p) n
      unfold base
      omega

theorem mixed (h : Exterior (run x t) a p) (l : 0<p) (g : Live (run x t)) :
    Exterior x (base a (8*p) t) (period (8*p) t) := by
  have f := scale h 8
  rw [Nat.mul_comm p 8] at f
  exact iterate f (by omega) (by omega) (Or.inl g)

theorem compressed (h : Exterior (run x t) a p) (l : 0<p) :
    Exterior x (base a (24*p) t) (period (24*p) t) := by
  have f := scale h 24
  rw [Nat.mul_comm p 24] at f
  exact iterate f (by omega) (by omega) (Or.inr (by omega))

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
