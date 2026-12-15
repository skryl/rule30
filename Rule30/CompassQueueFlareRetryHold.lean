import Rule30.CompassQueueFlareRetryFixed

/-! Each of three one-site vetoes makes the single stationary
pattern permanently absent. The fourth veto gives a real retry. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Center.Reverse (word)
open Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)

def firstCut := Copy.flip (start true false) 74
def sendCut := Copy.flip (run (start false true) 6) 69
def lastCut := Copy.flip (run (start false true) 790) 846

def Quiet (x : Row) := ∀ u,¬Fires (run x u)

theorem deny {x : Row} {d : Nat} (h : ∀ u,Wind (run x u) (d+u))
    (g : d=0 → x 74=false) (q : word (run x (790-d)) 844 3≠0) : Quiet x := by
  intro u f
  rcases (test (h u)).mp f with ⟨a,p,_⟩|⟨a,p⟩
  · rw [show u=0 by omega,run] at p
    exact Bool.false_ne_true ((g (by omega)).symm.trans (contact p))
  rw [show u=790-d by omega] at p
  exact q p

set_option maxRecDepth 5000 in
theorem firstWord : word (run firstCut 790) 844 3=3 := by
  have h : Top firstCut 42 (fuel true false ^^^ 2^32) := by
    rw [firstCut,start,show (74:Int)=42+↑(32:Nat) by decide,switch]
    exact supply _
  rw [show (844:Int)=42+↑(790:Nat)+12 by decide,sample h]
  decide +kernel

set_option maxRecDepth 5000 in
theorem sendWord : word (run sendCut 784) 844 3=3 := by
  have h : Top sendCut 48 (walk (fuel false true) 6 ^^^ 2^21) :=
    Tag.changed (upper false true) 6 21
  rw [show (844:Int)=48+↑(784:Nat)+12 by decide,sample h]
  decide +kernel

set_option maxRecDepth 5000 in
theorem lastWord : word lastCut 844 3=4 := by
  have h : Top lastCut 832 (walk (fuel false true) 790 ^^^ 2^14) :=
    Tag.changed (upper false true) 790 14
  rw [show (844:Int)=832+↑(12:Nat) by decide,Rounds.packed (h.higher 12)]
  decide +kernel

theorem veto : Quiet firstCut ∧ Quiet sendCut ∧ Quiet lastCut := by
  refine ⟨deny (d:=0) ?_ ?_ ?_,deny (d:=6) ?_ (by decide) ?_,
    deny (d:=790) ?_ (by decide) ?_⟩
  · intro u
    exact vetoWind (d:=0) (k:=0) (j:=74) (prepared _) (by decide) (by decide) u
  · intro _
    decide
  · exact fun h => (by decide : 3≠0) (firstWord.symm.trans h)
  · intro u
    exact vetoWind (d:=6) (k:=1) (j:=69) (prepared _) (by decide) (by decide) u
  · exact fun h => (by decide : 3≠0) (sendWord.symm.trans h)
  · intro u
    exact vetoWind (d:=790) (k:=72) (j:=846) (prepared _) (by decide) (by decide) u
  exact fun h => (by decide : 4≠0) (lastWord.symm.trans h)

theorem retryHit (t : Nat) : Fires (run (Copy.flip (start true true) 74) t) ↔ t=790 := by
  rw [retry,exact]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
