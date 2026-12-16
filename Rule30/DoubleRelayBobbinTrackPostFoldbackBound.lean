import Rule30.DoubleRelayBobbinTrackPostFoldbackDrop
import Rule30.DoubleRelayBobbinTrackPostFoldbackConstant

/-! Uniform bound for pulling a periodic western tail back any number
of ticks. The only extra odd factor is three, and it is dispensable
on every nonconstant terminal tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

variable {x : Row} {a p t : Nat}

def period (p t : Nat) := 2^((t+1)/2)*p
def base (a p t : Nat) := a + 11*(period p t-p)

theorem twice (h : Exterior (Rule30.step (Rule30.step x)) a p) (l : 0<p)
    (w : Live (Rule30.step (Rule30.step x)) ∨ 3∣p) :
    Exterior x (a+9*p+4) (2*p) := by
  rcases splitLive h l with e|⟨b,e⟩
  · exact doubleLive h l e
  cases w with
  | inl u => exact doubleLive h l u
  | inr m => exact enlarge (once (plain e m) l m) (by omega)

theorem minimum (h : Exterior x a p) (l : 0<p) (w : Live x ∨ 3∣p) : 2≤p := by
  rcases w with g|m
  · apply Nat.le_of_not_lt
    intro b
    have f := solid h l (x (-↑a-1)) (fun i u v => congrArg x (by omega))
    obtain ⟨i,u,v⟩ := g (!(x (-↑a-1))) (-↑a)
    rw [f _ u] at v
    cases e : x (-↑a-1) <;> rw [e] at v <;> contradiction
  omega

theorem bigger (p t : Nat) : p≤period p t := by
  have l : 0<2^((t+1)/2) := Nat.two_pow_pos _
  simpa using Nat.mul_le_mul_right p l

theorem next (p t : Nat) : period p (t+2)=period (2*p) t := by
  rw [period,period,show (t+2+1)/2=(t+1)/2+1 by omega,Nat.pow_succ,Nat.mul_assoc]

theorem iterate (h : Exterior (run x t) a p) (l : 0<p) (w : Live (run x t) ∨ 3∣p) :
    Exterior x (base a p t) (period p t) := by
  induction t using Nat.strongRecOn generalizing a p with
  | ind t ih =>
    have s := minimum h l w
    match t with
    | 0 => simpa [run,base,period] using h
    | 1 =>
      have v : Exterior x (a+3*p+2) (2*p) := by
        rcases w with g|m
        · exact single h l g
        exact once h l m
      change Exterior x (a+11*(2*p-p)) (2*p)
      exact enlarge v (by omega)
    | n+2 =>
      have f : Exterior (run x n) (a+9*p+4) (2*p) := twice h l w
      have m : Live (run x n) ∨ 3∣2*p := by
        rcases w with g|d
        · exact Or.inl (previousLive (previousLive g))
        exact Or.inr (by omega)
      have z := ih n (by omega) f (by omega) m
      rw [base,next]
      apply enlarge z
      have := bigger (2*p) n
      unfold base
      omega

theorem compressed (h : Exterior (run x t) a p) (l : 0<p) :
    Exterior x (base a (3*p) t) (period (3*p) t) := by
  have f := scale h 3
  rw [Nat.mul_comm p 3] at f
  exact iterate f (by omega) (.inr (by omega))

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
