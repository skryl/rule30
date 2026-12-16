import Rule30.QueueVetoFuseTrackSpliceTransition

/-! Enter the certified reverse trajectories from a junction of
two Flare phases, with the first symbol of the eastern half flipped.
Only a finite eastern prefix is required. -/
namespace Rule30.QueueVeto.FuseTrack.Splice
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

def Join (x : Row) (r p q : Int) :=
  Base x r p ∧ Match x r 184 (cover q ^^^ 1)

def Seed (p q : Int) (d : Nat) (a : Tile) :=
  a.p%143=(p+↑d)%143 ∧ d+a.n≤184 ∧ 3*d+a.credit≤359 ∧
    (cover q ^^^ 1)%2^(d+a.n)=pack (cover p) d a.u

variable {x : Row} {r p q : Int} {a : Tile} {d : Nat}

theorem Join.phase {s t : Int} (h : Join x r p q)
    (u : p%143=s%143) (v : q%143=t%143) : Join x r s t := by
  refine ⟨h.1.phase u,?_⟩
  rw [cover,←v]
  exact h.2

theorem Join.enter (h : Join x r p q) (l : Seed p q d a) :
    Fits x (r+↑d) a := by
  obtain ⟨u,v,_,b⟩ := l
  have y : Match x r (d+a.n) (pack (cover p) d a.u) := by
    intro i g
    rw [←b,Nat.testBit_mod_two_pow,decide_eq_true g,Bool.true_and]
    exact h.2 _ (by omega)
  constructor
  · intro i z
    by_cases w : i<r
    · rw [h.1 i w];exact same (by omega)
    have c := y (i-r).toNat (by omega)
    rw [left (by omega),read _ _ (by omega),show r+↑(i-r).toNat=i by omega] at c
    exact c.trans (same (by omega))
  intro i w
  have c := y (d+i) (by omega)
  rw [right (by omega),show d+i-d=i by omega,
    show r+↑(d+i:Nat)=r+↑d+↑i by omega] at c
  exact c

end Rule30.QueueVeto.FuseTrack.Splice
