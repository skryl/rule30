import Rule30.DoubleRelayBobbinTrack

/-! Every finite all-zero source word eventually empties. A
singleton at global zero survives exactly one extra sweep. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine Stops)
set_option Elab.async false

theorem thin_zeros (n : Nat) :
    thin (List.replicate n false)=List.replicate ((n+1)/2) false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      rw [List.replicate_succ,List.replicate_succ,thin,ih k (by omega),
        show (k+2+1)/2=(k+1)/2+1 by omega,List.replicate_succ]

theorem emit_zeros (P : Word) (n : Nat) :
    (List.replicate n false).flatMap (emit P)=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatMap_cons,ih];rfl

theorem zeros (P : Word) (p : Bool) (n : Nat) :
    Stops (machine P).compile (p,List.replicate n false) := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    match n with
    | 0 => exact ((machine P).terminal _).mpr ⟨0,rfl⟩
    | 1 =>
      cases p
      · exact ((machine P).terminal _).mpr ⟨2,rfl⟩
      exact ((machine P).terminal _).mpr ⟨1,rfl⟩
    | k+2 =>
      rw [shifted (machine P) _ 1,Machine.state,Machine.state]
      cases p
      · rw [halve,thin_zeros]
        exact ih _ (by omega) _
      rw [substitute,List.replicate_succ,List.tail_cons,thin_zeros,emit_zeros]
      exact ih _ (by omega) _

theorem zero (P : Word) (n : Nat) : Stops (machine P).compile (false,List.replicate n false) :=
  zeros P false n

end Rule30.DoubleRelay.Bobbin.Track
