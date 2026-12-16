import Rule30.MarchVaultState

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

/-! A finite western program can choose the gate separately from
the delay and receive a guaranteed reusable record. -/

def tape (n : Nat) (f : Fin 16) (tail : List Command) :=
  loader :: (List.replicate n retain ++ gate f :: tail)

def prep (n : Nat) (f : Fin 16) (tail : List Command) :=
  Drive.finite (tape n f tail)

variable {p : Program} {x y : Bool} {z : Row} {n k : Nat}

theorem length (n : Nat) (f : Fin 16) (s : List Command) :
    (tape n f s).length=n+2+s.length := by
  simp [tape];omega

theorem carriage (x y : Bool) (f : Fin 16) (s : List Command) (h : k≤n) :
    At (install (prep n f s) x y) (prep n f s) (k+1) (record x y) := by
  rw [Nat.add_comm]
  apply (loaded (prep n f s) rfl x y).park
  intro i l
  rw [prep,Drive.finite,tape,Nat.add_comm,List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [List.length_replicate];omega),
    List.getElem?_replicate,if_pos (by omega)]

theorem select (n : Nat) (f : Fin 16) (s : List Command) :
    prep n f s (n+1)=some (gate f) := by
  rw [prep,Drive.finite,tape,List.getElem?_cons_succ,
    List.getElem?_append_right (by simp),
    List.length_replicate,Nat.sub_self]
  rfl

theorem next (n : Nat) (f : Fin 16) (s : List Command) (i : Nat) :
    prep n f s (n+2+i)=s[i]? := by
  rw [prep,Drive.finite,tape,show n+2+i=n+(i+1)+1 by omega,
    List.getElem?_cons_succ,List.getElem?_append_right (by simp),
    List.length_replicate,show n+(i+1)-n=i+1 by omega,List.getElem?_cons_succ]

theorem future (n : Nat) (f : Fin 16) (s : List Command) :
    Drive.skip (prep n f s) (n+2)=Drive.finite s := by
  funext i
  exact next n f s i

end Rule30.MovingReel.March.Vault
