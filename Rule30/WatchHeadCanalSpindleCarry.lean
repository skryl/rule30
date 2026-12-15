import Rule30.WatchHeadCanalSpindleDiagnostic

/-! Each of the three earlier head interventions on 100 and
101 puts the moving band outside all 64 clock residues at the
actual generated mark. Changing the generated ray excludes all
marked parses at that date too. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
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

def rejected (c : Bool) (d r : Nat) :=
  ¬Binary.Mark (sender (mixed c)) [2,0] 1 (evaluated (mixed c) d r (contact (mixed c)))

def outside (c : Bool) (d r : Nat) := ∀m : Fin 64,¬∀i : Fin 15,
  (upperEdit (mixed c) d r (contact (mixed c))).testBit (25+i.val)=
    (Ray.walk (fuel (mixed c)) m.val).testBit (25+i.val)

variable {c : Bool}

private theorem impossible (l : d≤contact (mixed c)) (u : outside c d r) :
    rejected c d r := by
  rintro ⟨k,w,_,h⟩
  let q := sender (mixed c)
  let b := Binary.bits q 2 k (true::w)
  let n := q.offset (Binary.age k (true::w)) b
  have a : ∀i>q.tap b,i≤q.d → evaluated (mixed c) d r (contact (mixed c)) i=q.row n i :=
    (q.band ..).mp h
  have s : 4≤q.E.log2 := (Nat.le_log2 (by cases c <;> decide +kernel)).mpr
    (by cases c <;> decide +kernel)
  have g : 6≤b := by unfold b Binary.bits Binary.capacity;omega
  have y : q.tap 6=25 := atTap _ 6 24 (by cases c <;> decide +kernel)
  have f : q.tap b≤25 := by
    rcases Nat.lt_or_eq_of_le g with z|z
    · have := q.decreasing z;omega
    rw [←z,y];omega
  apply u ⟨n%64,by omega⟩;intro i
  have e := (q.band ..).mp ((q.residue n (n%64) 6).mpr (by omega))
  have z : q.d=40 := rfl
  rw [←carried (r:=r) (s:=mixed c) l,←tapBit (mixed c)]
  exact (a _ (by omega) (by omega)).trans (e _ (by omega) (by omega))

private theorem generatedOff (l : d≤contact (mixed c)) : rejected c d 29 := by
  let q := sender (mixed c)
  let t := contact (mixed c)
  rw [rejected,compared _ _ _ _ 4 l (addresses _).2.2.2]
  have e : q.E+t=Binary.age 3 (true::(if c then [false,true,false] else [false])) :=
    by cases c <;> decide +kernel
  exact Binary.noMark e (Fork.contrast (t:=d) (d:=t-d) (by
    rw [Nat.add_sub_cancel' l,show q.P=1 by rfl,Nat.one_mul])) _ _

set_option maxRecDepth 6000
set_option maxHeartbeats 15000000

theorem carriedEdits (c : Bool) :
    rejected c 0 33 ∧ rejected c 65 32 ∧ rejected c 71 30 ∧
    rejected c 65 29 ∧ rejected c 71 29 ∧ rejected c 83 29 ∧
    rejected c (contact (mixed c)) 29 := by
  refine ⟨impossible ?_ ?_,impossible ?_ ?_,impossible ?_ ?_,
    generatedOff ?_,generatedOff ?_,generatedOff ?_,generatedOff (Nat.le_refl _)⟩
  all_goals cases c <;> first | decide +kernel | unfold outside;decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
