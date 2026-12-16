import Rule30.MovingReelSieveStart

/-!
An entire True, False, True sequence. The third return reads exactly
the source bits of the next substitution. It does not expand those
bits a second time.
-/
namespace Rule30.MovingReel.Sieve
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (thin thin_length thin_at thin_tail machine substitute halve emit)
open DoubleRelay.Bobbin.Weave (Machine)
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit)
open Gauge (base)

def odd (v : Word) := thin v.tail
def archive (v : Word) := field base 0 (thin v)
def row (v : Word) := launch (field (archive v) 0 (odd v))
def startAt (v : Word) := run (row v) 143
def result (v : Word) := image (odd v)
def half (v : Word) := thin (result v)
def selected (v : Word) := odd (half v)

variable {v : Word} {i k : Nat} {b : Bool}

theorem finite (v : Word) (j : Int) (l : j<Bloom.west (v.length+1) ∨ -127<j) :
    row v j=bit (246+j) := by
  rcases l with l|l
  · have f := fieldPatch (y:=base) bare Bloom.basis 0 (thin v)
    have g := launchPatch (fieldPatch (bare.field _ _) f 0 (odd v))
    exact g.expand (m:=v.length+1) (by rw [odd,thin_length,thin_length,List.length_tail];omega) _ l
  exact eastPatch _ _ l

theorem loaded (v : Word) : Ready (startAt v) (field (archive v) 0 (odd v)) :=
  (enter ((bare.field _ _).field _ _)).1

theorem returns (v : Word) :
    Ready (run (startAt v) (11*(result v).length)) (archive v) :=
  ((loaded v).advance (bare.field _ _)).1

theorem quiet (v : Word) (t : Nat) : ¬lit (run (row v) t) := by
  by_cases l : t<143
  · exact (enter ((bare.field _ _).field _ _)).2 _ l
  rw [show t=143+(t-143) by omega,run_add]
  have q := (loaded v).advance (bare.field _ _)
  by_cases h : t-143<11*(result v).length
  · exact q.2 _ h
  rw [show t-143=11*(result v).length+(t-143-11*(result v).length) by omega,run_add]
  have p := (returns v).advance bare
  by_cases m : t-143-11*(result v).length<11*(image (thin v)).length
  · exact p.2 _ m
  rw [show t-143-11*(result v).length=11*(image (thin v)).length+
      (t-143-11*(result v).length-11*(image (thin v)).length) by omega,run_add]
  exact still p.1 _

theorem streams (l : i<(result v).length) :
    (result v)[i]?=some (one (startAt v) i) ∧ Output (startAt v) i i (one (startAt v) i) := by
  simpa only [Nat.zero_add] using (loaded v).render (bare.field _ _) l

theorem bitAt (a : (result v)[i]?=some b) : Output (startAt v) i i b := by
  have l : i<(result v).length := by
    apply Nat.lt_of_not_ge;intro q
    rw [List.getElem?_eq_none q] at a;contradiction
  rw [←Option.some.inj ((streams l).1.symm.trans a)]
  exact (streams l).2

theorem halved (a : (half v)[i]?=some b) : two (startAt v) (2*i)=b := by
  rw [half,thin_at] at a
  rw [(bitAt a).2.1,decide_eq_true (by omega : 2*i%2=0),Bool.and_true]

theorem filtered (a : (selected v)[i]?=some b) :
    let j := 4*i+2
    one (startAt v) j=b ∧ two (startAt v) j=b ∧ three (startAt v) j=b := by
  rw [selected,odd,thin_tail,half,thin_at,show 2*(2*i+1)=4*i+2 by omega] at a
  have m := bitAt a
  dsimp only
  rw [m.1,m.2.1,m.2.2,decide_eq_true (by omega : (4*i+2)%2=0),
      decide_eq_true (by omega : (4*i+2)%4=2),Bool.and_true]
  exact ⟨rfl,rfl,rfl⟩

theorem parity (u : Word) : (image u).length%2=u.length%2 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [image,List.flatMap_cons,List.length_append,List.length_cons]
    unfold image program at ih
    cases b <;> simp only [emit,program,Bool.false_eq_true,if_true,if_false,
      List.length_cons,List.length_nil] <;> omega

theorem programSteps (l : v.length%4=3) :
    let m := machine program
    m.state (true,v) 1=(false,result v) ∧ m.state (true,v) 2=(true,half v) ∧
    m.state (true,v) 3=(decide ((half v).length%2=0),image (selected v)) := by
  have p : (result v).length%2=1 := by
    rw [result,parity,odd,thin_length,List.length_tail];omega
  have f : (machine program).state (true,v) 1=(false,result v) := by
    change (machine program).turn (true,v)=_
    rw [substitute,show v.length%2=1 by omega];rfl
  have g : (machine program).state (true,v) 2=(true,half v) := by
    rw [Machine.state,f,halve,p];rfl
  exact ⟨f,g,by rw [Machine.state,g,substitute];rfl⟩

end Rule30.MovingReel.Sieve
