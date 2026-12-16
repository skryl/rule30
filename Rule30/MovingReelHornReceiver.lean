import Rule30.MovingReelHornSync

/-!
An active-low receiver for the three-stage computation. A single
test follows the emitted word. The marker indicates whether the
control stream for the next substitution contains a high.
-/
namespace Rule30.MovingReel.Horn
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open Sieve (Tip Ready field image Output one two three program)
open DoubleRelay.Bobbin.Track (emit)
open Ballot (probe)
open Bloom (Safe)
open Gauge (heard)

def input (w : Word) (y : Row) := field (probe y) 0 w
def Contact (z : Row) (n : Nat) := ∃i<n,three z i=true

variable {z y : Row} {k n : Nat} {u w : Word}

theorem SafeOpen (a : Safe y) : Open y := by
  refine ⟨?_,fun j l=>a.clear _ (by omega)⟩
  intro j h l
  rw [a.clear _ (by omega),Sieve.bare j h l]

theorem plainWord (p : true∉w) : true∉image w := by
  induction w with
  | nil => simp [image]
  | cons b w ih =>
    have q : true≠b ∧ true∉w := by simpa using p
    have e : b=false := by cases b; rfl;exact (q.1 rfl).elim
    rw [e,image,List.flatMap_cons,show emit program false=[false] from rfl]
    exact fun h=>by rcases List.mem_cons.mp h with e|e;contradiction;exact ih q.2 e

theorem index (n : Nat) (p : true∈w) :
    ∃i,(image w)[i]?=some true ∧ (n+i)%4=2 := by
  induction w generalizing n with
  | nil => contradiction
  | cons b w ih =>
    rw [image,List.flatMap_cons]
    cases b
    · obtain ⟨i,h,m⟩ := ih (n+1) (by simpa using p)
      exact ⟨i+1,h,by omega⟩
    let i := (6-n%4)%4
    refine ⟨i,?_,by unfold i;omega⟩
    have l : i<4 := Nat.mod_lt _ (by decide)
    rw [List.getElem?_append_left (by change i<9;omega)]
    exact (by decide : ∀j : Fin 4,(emit program true)[j.val]?=some true) ⟨i,l⟩

theorem Live.contact (f : Live z (field y 0 w)) (a : Open y) :
    Contact z (image w).length ↔ true∈w := by
  constructor
  · rintro ⟨i,h,g⟩
    have q := f.render a h
    rw [q.2.2.2,Bool.and_eq_true] at g
    exact Classical.byContradiction (fun p=>plainWord p
      (List.mem_of_getElem? (q.1.trans (congrArg some g.1))))
  intro h
  obtain ⟨i,q,m⟩ := index 0 h
  have l : i<(image w).length := by
    apply Nat.lt_of_not_ge;intro e
    rw [List.getElem?_eq_none e] at q;contradiction
  have d := f.render a l
  refine ⟨i,l,?_⟩
  rw [d.2.2.2,Option.some.inj (d.1.symm.trans q),decide_eq_true m]
  rfl

theorem report (w : Word) (a : Safe y) :
    heard (input w y) (span w+163) (true∉w) := by
  have f : Live (input w y) (field (probe y) 0 w) := .inl rfl
  have c := SafeOpen a.check
  refine Gauge.heard.shift ?_ (fun _ l=>f.dark c l)
  constructor
  · intro g
    rw [input,plain c g]
    exact Ballot.wins _
  intro g
  exact a.check.after (f.mark c (Classical.byContradiction g))

theorem alarm (w : Word) (a : Safe y) :
    heard (input w y) (span w+163) (¬Contact (input w y) (image w).length) := by
  have f : Live (input w y) (field (probe y) 0 w) := .inl rfl
  rw [f.contact (SafeOpen a.check)]
  exact report _ a

theorem marker (w : Word) (a : Safe y) :
    run (input w y) (span w) 9=true ↔ Contact (input w y) (image w).length := by
  have f : Live (input w y) (field (probe y) 0 w) := .inl rfl
  have c := SafeOpen a.check
  rw [f.contact c]
  constructor
  · intro e
    apply Classical.byContradiction;intro g
    rw [input,plain c g,c.2 9 (by decide)] at e
    rw [Gauge.base,Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic] at e
    revert e;decide +kernel
  intro h
  exact Ballot.Marked.marker (f.mark c h)

end Rule30.MovingReel.Horn
