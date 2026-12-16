import Rule30.TrackFrontDecisionWord

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

open QueueVeto.FuseTrack.Splice (read eval left right)

variable {x : Row} {q a b p : Int} {n w j y : Nat}

theorem stops (h : Spot x q a) (e : p%143=(q+a)%143)
    (c : Prefix (code x a) n w) (u : 4≤n) (d : dead p n w) :
    Terminal x q a := by
  rcases d with ⟨rfl,f⟩|⟨rfl,f⟩
  · right;left
    refine ⟨h.1.phase e.symm,?_⟩
    rcases f with v|⟨l,v⟩
    · exact .inl ((crop c u).trans v)
    exact .inr ((crop c l).trans v)
  right;right
  refine ⟨h.1.phase e.symm,?_⟩
  rw [crop c u]
  exact f

theorem prediction (h : Spot x q a) (e : p%143=(q+a)%143)
    (c : Prefix (code x a) n w) :
    Prefix (code (step x) (a-1)) n (drive (pack (cover (p-2)) 2 w)) := by
  have o (t : Nat) (l : t<n+2) :
      (pack (cover (p-2)) 2 w).testBit t=x (a-2+↑t) := by
    by_cases u : t<2
    · rw [left u,read _ _ (by omega),h.1 _ (by omega)]
      exact same (by omega)
    rw [right (by omega),←c _ (by omega),code]
    congr 1;omega
  intro t l
  rw [code,step,eval,o _ (by omega),o _ (by omega),o _ (by omega),
    show a-1+↑t-1=a-2+↑t by omega,show a-1+↑t+1=a-2+↑(t+2:Nat) by omega,
    show a-1+↑t=a-2+↑(t+1:Nat) by omega]

theorem enters (g : Spot x (q+39) b) (e : p%143=(q+a)%143)
    (r : a-1+↑j=b) (l : j<15) (c : Prefix (code x (a-1)) n y) :
    accepts p n y j := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases u : t<min n j
    · rw [←c t (by omega),code,g.1 _ (by omega),read _ _ (by omega)]
      rw [same (i:=q+39+b+(a-1+↑t-b)) (j:=p+38+↑t) (by omega)]
    rw [decide_eq_false u,Bool.false_and,Bool.false_and]
  intro u
  rw [←c j u,code,r,same (i:=p+38+↑j) (j:=q+39+b) (by omega)]
  exact g.2

theorem follows (r : a-1+↑j=b) (c : Prefix (code x (a-1)) n y) :
    (y >>> (j+1))%2^(min 3 (n-(j+1)))=
      (suffix x b).val%2^(min 3 (n-(j+1))) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases u : t<min 3 (n-(j+1))
  · unfold suffix;dsimp only
    rw [decide_eq_true u,Bool.true_and,Bool.true_and,Nat.testBit_shiftRight,
      ←c _ (by omega),code,Center.word_bit _ _ (by omega)]
    congr 1;omega
  rw [decide_eq_false u,Bool.false_and,Bool.false_and]

end Rule30.TrackFront.Decision
