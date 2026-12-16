import Rule30.MarchVaultTape
import Rule30.MarchVaultTable

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

/-! All sixteen truth tables on the same two rails with any number
of preceding and subsequent storage transfers. -/

open Rotor.Front.Pair.Compass.Queue.Flare (bit)

def program (n m : Nat) (f : Fin 16) := prep n f (List.replicate m retain)

def seed (n m : Nat) (f : Fin 16) (x y : Bool) := install (program n m f) x y

theorem computed (n : Nat) (f : Fin 16) (s : List Command) (x y : Bool) :
    At (install (prep n f s) x y) (prep n f s) (n+2) (stored (eval f x y)) :=
  (carriage x y f s (Nat.le_refl n)).go (select n f s) (table f x y)

theorem retained (n m : Nat) (f : Fin 16) (x y : Bool) {k : Nat} (h : k≤m) :
    At (seed n m f x y) (program n m f) (n+2+k) (stored (eval f x y)) := by
  apply (computed n f (List.replicate m retain) x y).park k
  intro i l
  rw [next,List.getElem?_replicate,if_pos (by omega)]

theorem output (n m : Nat) (f : Fin 16) (x y : Bool) {k : Nat} (h : k≤m) :
    run (seed n m f x y) (26*(n+2+k)) (position (n+2+k)+8)=eval f x y :=
  (retained n m f x y h).read

theorem fixed (n m : Nat) (f : Fin 16) (x y : Bool) (j : Int)
    (l : j < -845*↑(n+2+m:Nat)) : seed n m f x y j=bit (252+j) := by
  let a := tape n f (List.replicate m retain)
  have e : a.length=n+2+m := by unfold a; rw [length,List.length_replicate]
  have g : Drive.West (station (seed n m f x y) a.length)
      (Drive.skip (Drive.finite a) a.length) := by
    rw [e]
    exact (retained n m f x y (Nat.le_refl _)).1
  apply Drive.fixed g
  rw [e]
  exact l

theorem separated (n m : Nat) (f : Fin 16) (x y u v : Bool) (j : Int)
    (h : j≠3) (g : j≠4) : seed n m f x y j=seed n m f u v j :=
  shared _ _ _ _ _ h g

theorem east (n m : Nat) (f : Fin 16) (x y : Bool) (j : Int) (l : 10≤j) :
    seed n m f x y j=false := blank _ _ _ l

end Rule30.MovingReel.March.Vault
