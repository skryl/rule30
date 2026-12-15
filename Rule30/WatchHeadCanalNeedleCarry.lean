import Rule30.WatchHeadCanalNeedleDiagnostic

/-! Interventions at previous commands also remove the genuine
later Queue mark at tick 118. Earlier head edits put the top band
outside all sixteen possible clock residues. An intervention on the
generated ray alone still excludes every occupied mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
open Watched.Control.Motion.Vault (Ray.walk)

def evaluated (s : Case) (d r t : Nat) : Row := fun i => history s d r t (i+↑t)
def upperEdit (s : Case) (d r t : Nat) :=
  Ray.walk (Ray.walk (fuel s) d ^^^ 2^r) (t-d)

variable {s : Case} {d r t : Nat}

theorem carried (l : d≤t) :
    Fast.Top (evaluated s d r t) 1 (upperEdit s d r t) := by
  have q : Fast.Top (altered s d r) (1+↑d) (Ray.walk (fuel s) d ^^^ 2^r) := by
    intro i
    rw [altered,flip,trial,Nat.testBit_xor,Nat.testBit_two_pow,←(field s).run d i,Ruler.frame]
    split
    · rw [show r=i by omega,decide_eq_true rfl,Bool.xor_true]
      congr 2;omega
    rw [decide_eq_false (by omega),Bool.xor_false]
    congr 1;omega
  intro i
  rw [evaluated,history,if_neg (by omega),upperEdit,←q.run (t-d) i,Ruler.frame]
  congr 1;omega

theorem compared (s : Case) (d r t i : Nat) (l : d≤t)
    (a : (sender s).tap i=1+↑r) :
    evaluated s d r t=Fork.viewed (sender s) i d (t-d) := by
  funext j
  rw [evaluated,history,if_neg (by omega),Fork.viewed,cut _ _ _ _ a,Nat.add_sub_cancel' l]

def rejected (d r : Nat) := ¬Binary.Mark (sender later) [2,0] 1 (evaluated later d r 118)

def outside (d r : Nat) := ∀m : Fin 16,¬∀i : Fin 13,
  (upperEdit later d r 118).testBit (37+i.val)=
    (Ray.walk (fuel later) (2*m.val)).testBit (37+i.val)

private theorem impossible (l : d≤118) (u : outside d r) : rejected d r := by
  rintro ⟨k,w,_,h⟩
  let q := sender later
  let b := Binary.bits q 2 k (true::w)
  let n := q.offset (Binary.age k (true::w)) b
  have a : ∀i>q.tap b,i≤q.d → evaluated later d r 118 i=q.row n i := (q.band ..).mp h
  have g : 4≤b := by unfold b Binary.bits;rw [List.length_cons];omega
  have f : q.tap b≤37 := by
    have h' : q.tap 4=37 := child
    rcases Nat.lt_or_eq_of_le g with y|y
    · have := q.decreasing y;omega
    rw [←y,h'];omega
  apply u ⟨n%16,by omega⟩;intro i
  have e := (q.band ..).mp ((q.residue n (n%16) 4).mpr (by omega))
  have z : q.d=50 := rfl
  have y : q.tap 4=37 := child
  rw [←carried (r:=r) (s:=later) l,←tapBit later]
  exact (a _ (by omega) (by omega)).trans (e _ (by omega) (by omega))

private theorem generatedOff (l : d≤118) : rejected d 36 := by
  rw [rejected,compared _ _ _ _ 4 l child]
  exact Binary.noMark (j:=3) (n:=59) (v:=[]) (by rfl)
    (Fork.contrast (t:=d) (d:=118-d) (by rw [Nat.add_sub_cancel' l];rfl)) _ _

set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

theorem carriedEdits :
    rejected 0 43 ∧ rejected 82 41 ∧ rejected 94 40 ∧
    rejected 82 36 ∧ rejected 94 36 ∧ rejected 118 36 :=
  ⟨impossible (by decide) (by unfold outside;decide +kernel),impossible (by decide) (by unfold outside;decide +kernel),
    impossible (by decide) (by unfold outside;decide +kernel),generatedOff (by decide),
    generatedOff (by decide),generatedOff (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
