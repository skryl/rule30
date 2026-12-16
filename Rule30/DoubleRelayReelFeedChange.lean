import Rule30.DoubleRelayReelFeedStream

/-!
Any of the three packet digits can be changed by itself at any visit.
Every admitted third digit is used at the next turn. Reversing it always
reverses the returned second bit without disturbing future admission.
-/
namespace Rule30.DoubleRelay.Reel.Feed
open Packet Routing Routing.Op
open Nand (Pair frame)
set_option Elab.async false

inductive Digit
  | a | b | c
  deriving DecidableEq

namespace Digit

def site : Digit → Int
  | a => 3
  | b => 7
  | c => 4

def edit (j : Digit) (x : Row) := Recurrent.toggle x j.site

def changed (j : Digit) (p : Pair) (c : Bool) : Pair × Bool :=
  match j with
  | .a => ((!p.1,p.2),c)
  | .b => ((p.1,!p.2),c)
  | .c => (p,!c)

theorem only (j : Digit) (x : Row) (i : Int) : j.edit x i ≠ x i ↔ i=j.site :=
  Recurrent.toggle_one _ _ _

theorem bits (j : Digit) (p : Pair) (c : Bool) :
    row p c ^^^ (1 <<< j.site.toNat)=row (j.changed p c).1 (j.changed p c).2 := by
  obtain ⟨a,b⟩ := p
  cases j <;> decide +revert +kernel

end Digit

variable {x : Row} {p : Pair} {c : Bool} {i : Nat} {f : Stream}

theorem Live.edit (h : Live x f i p c) (j : Digit) :
    Live (j.edit x) f i (j.changed p c).1 (j.changed p c).2 := by
  constructor
  · intro l hl
    have g : 0≤j.site := by cases j <;> decide
    rw [Digit.edit,Recurrent.toggle,if_neg (by omega)]
    exact h.west _ hl
  · have a := Recurrent.changed h.data j.site.toNat
    rw [j.bits,show 0+(j.site.toNat:Int)=j.site by cases j <;> decide] at a
    exact a

theorem Live.replay (h : Live x f i p c) (k : Nat) (j : Digit) (n : Nat) :
    let z := frame x k
    let r := j.changed (Nand.read z) (z 4)
    let w := frame (j.edit z) n
    (Nand.read w,w 4)=trace f (i+k) r.1 r.2 n := by
  have a := h.again k
  have e := ((a.edit j).again n).data.read
  dsimp only
  rw [a.data.read.1,a.data.read.2]
  exact Prod.ext e.1 e.2

/-- One common sensitive input for all three actual sites. -/
theorem Live.sensitive (h : Live x f i (true,true) true) (j : Digit) :
    run x 12 1=true ∧ run (j.edit x) 12 1=false ∧ frame x 1 3=false ∧
    frame (j.edit x) 1 3=true := by
  have a := h.edit j
  have e := contact (y:=(restore (f i)).load (tape f (i+1))) h.prepared h.data
  have b := contact (y:=(restore (f i)).load (tape f (i+1))) a.prepared a.data
  have d : (update (j.changed (true,true) true).1 (j.changed (true,true) true).2).1=true :=
    by cases j <;> rfl
  have w := congrArg Prod.fst h.next.data.read.1
  have g := (congrArg Prod.fst a.next.data.read.1).trans d
  dsimp only [Nand.read] at w g
  exact ⟨e,b.trans (congrArg Bool.not d),w,g⟩

/-- The freshly written C, at the next visit, always affects the second
output. The following C is unchanged even if the current one is flipped. -/
theorem Live.consume (h : Live x f i p c) (k : Nat) :
    let z := frame x k
    let y := frame z 1
    let v := frame (Digit.c.edit y) 1
    let w := frame y 1
    y 4=(!z (-34)) ∧ v 7≠w 7 ∧ v 4=w 4 ∧
    (v 3≠w 3 ↔ y 7=true) := by
  have a := h.again k
  have u := a.next
  have d := (u.edit .c).next
  have first : frame (frame x k) 1 4=(!frame x k (-34)) := by
    rw [u.data.read.2,a.port,Bool.not_not]
  have e (p : Pair) (c r : Bool) :
      (update (update p c) (!r)).2 ≠ (update (update p c) r).2 ∧
      ((update (update p c) (!r)).1 ≠ (update (update p c) r).1 ↔ (update p c).2=true) := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  have v := e (trace f i p c k).1 (trace f i p c k).2 (f (i+k))
  have z : Nand.read (frame (Digit.c.edit (frame (frame x k) 1)) 1)=
      update (update (trace f i p c k).1 (trace f i p c k).2) (!f (i+k)) :=
    d.data.read.1
  rw [← z,← u.next.data.read.1,← u.data.read.1] at v
  dsimp only [Nand.read] at v
  exact ⟨first,v.1,d.data.read.2.trans u.next.data.read.2.symm,v.2⟩

end Rule30.DoubleRelay.Reel.Feed
