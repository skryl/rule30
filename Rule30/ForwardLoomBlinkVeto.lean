import Rule30.ForwardLoomBlinkHistory

/-! On every balanced negative, no nonempty tape passes the
complete test at the positive strobe. At the true first mark,
a one-site head veto removes every high parse. The following
ordinary tick supplies a separate one-site veto and restoration. -/
namespace Rule30.SparseTag.Ratio.Blink
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open ForwardLoom.Scale (detector)
open ForwardLoom.Blink renaming difference → changed

variable (n : Nat)

theorem miss {m : Nat} (h : m≤2*(n+1)) (j : Nat) (b : Bool) (v : Bits) :
    let c := clock n (launch 0 (Dial.silent n m))
    c.parse (c.row (age n)) j (b::v)=false := by
  have l := Dial.length n m h
  have e : Dial.silent n m≠raw n true := by
    intro r
    have g := (Ratio.source n true).mpr rfl
    rw [←r] at g
    exact Dial.no n m g
  exact Strike.mismatched (c:=clock n (launch 0 (Dial.silent n m)))
    (x:=closed (Dial.record n m)) (y:=Depth.line (3*(n+1)) (n+1) false)
    (l.trans (length n true).symm) e rfl (arrival n)
    (Nat.le_trans (Nat.le_of_eq l) (lower n).1) j b v

def entry := launch 0 (raw n true)
def altered : Row := fun i => edit n (entry n) (i+↑(ticks n))

theorem rightmost :
    let c := clock n (entry n)
    Rightmost (altered n) (c.row (age n)) (c.tap (address n+1)) := by
  let c := clock n (entry n)
  have g (i : Int) : c.row (age n) i=contact n (entry n) (i+↑(ticks n)) := by
    rw [Clock.row,Ruler.frame,show c.P=2^28*rate n from period ..]
    rfl
  have h := location n (entry n)
  refine ⟨?_,?_⟩
  · rw [altered,g,h]
    exact (changed _ _ _).mpr rfl
  intro i l
  rw [altered,g]
  apply Classical.byContradiction
  intro u
  have a := (changed _ _ _).mp u
  omega

theorem erased (i : Nat) (w : Bits) :
    (clock n (entry n)).parse (altered n) i (true::w)=false :=
  Clock.erased (c:=clock n (entry n)) (n:=age n) (j:=address n)
    (w:=[false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
      Depth.group ((half n+1)/2))) (arrival n) (rightmost n) i w

theorem vetoes :
    let e := entry n
    (∀i,edit n e i≠contact n e i ↔ i=head n) ∧
    (∀i,veto n e i≠next n e i ↔ i=pin n) ∧
    (∀i,rescue n e i≠step (edit n e) i ↔ i=pin n) ∧
    ¬(clock n e).Mark program.size 3 (altered n) ∧
    detector.eventually (clock n e).x ∧
    ¬detector.eventually (edit n e) ∧ ¬detector.eventually (veto n e) ∧
    detector.eventually (rescue n e) := by
  refine ⟨changed _ _,changed _ _,changed _ _,?_,(result n _).mpr (on n),?_⟩
  · rintro ⟨i,v,_,g⟩
    rw [erased] at g
    cases g
  obtain ⟨a,b,c⟩ := reversed n (entry n)
  rw [show value n (entry n)=true from on n] at a b c
  exact ⟨fun h => Bool.false_ne_true (a.mp h).symm,fun h => Bool.false_ne_true (b.mp h).symm,c.mpr rfl⟩

end Rule30.SparseTag.Ratio.Blink
