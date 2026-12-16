import Rule30.CompassQueueFlareHeraldPatch

/-! Complete diagnostic tables on the four newly generated cells, and
on the three remaining cells after the first generated zero has gone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

def scatter (w : Nat) :=
  64*((w/8)%2)+32*((w/4)%2)+8*((w/2)%2)+w%2

def rewrite (n : Nat) (u : Fin 16) :=
  patch (run (board n true) 170) (site n) 183 (scatter u.val ^^^ scatter 6)

def revise (n : Nat) (u : Fin 8) :=
  patch (run (board n true) 182) (site n) 195 (scatter u.val ^^^ scatter 2)

def waitFour (u : Fin 16) :=
  [65,72,72,62,72,62,93,65,72,72,65,65,65,65,124,65][u.val]!

def waitThree (u : Fin 8) := [71,83,92,113,73,61,73,71][u.val]!

def dueFour (u : Fin 16) := 6+(11*waitFour u+31)
def dueThree (u : Fin 8) := 5+(11*waitThree u+31)

private theorem allFour : ∀ u : Fin 16, Rounds.waits
    (check 5 6 183 (scatter u.val ^^^ scatter 6) (waitFour u) (decide (u.val=6)))
    15 (fuel true)=true := by decide +kernel

private theorem allThree : ∀ u : Fin 8, Rounds.waits
    (check 6 5 195 (scatter u.val ^^^ scatter 2) (waitThree u) (decide (u.val=2)))
    16 (fuel true)=true := by decide +kernel

theorem four (n : Nat) (u : Fin 16) : Result (rewrite n u) n (dueFour u) (decide (u.val=6)) :=
  trial n (by decide) (by decide) (by decide) (allFour u)

theorem three (n : Nat) (u : Fin 8) : Result (revise n u) n (dueThree u) (decide (u.val=2)) :=
  trial n (by decide) (by decide) (by decide) (allThree u)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
