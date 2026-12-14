import Rule30.WatchShield

namespace Rule30.Watched.Control.Edge

def split (x : Nat) : Nat × Nat :=
  if h : x%128=50 then
    let z := split (x/128)
    (z.1+1,z.2)
  else (0,x)
termination_by x
decreasing_by omega

theorem pack_split (x : Nat) : packed (split x).1 (split x).2=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [split]
    split
    · dsimp only
      rw [packed,ih _ (by omega),block]
      omega
    rfl

theorem unique (x : Nat) (h : x%128≠50) (n : Nat) : split (packed n x)=(n,x) := by
  induction n with
  | zero => rw [packed,split,dif_neg h]
  | succ n ih =>
    rw [packed,split,dif_pos (show block _%128=50 by unfold block;omega)]
    dsimp only
    rw [show block (packed n x)/128=packed n x by unfold block;omega,ih]

theorem normalized (x : Nat) : (split x).2%128≠50 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [split]
    split
    · exact ih _ (by omega)
    assumption

end Rule30.Watched.Control.Edge
