import Rule30.BobbinTritErase
import Rule30.ForwardLoomBobbinSpoolErase

/-! The active write is necessary for the very next active head.
At the same absolute command the edited execution reads zero.
The loss in queue length then becomes unbounded when measured at
the corresponding sweep boundaries. -/
namespace Rule30.ForwardLoom.Bobbin.Trit
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Port)
set_option Elab.async false
set_option maxRecDepth 12000

def suffix (d : Digit) (r : Tape) := others d++pack r

theorem split (l r : Tape) (d : Digit) :
    pack (l++d::r)=pack l++d::suffix d r := by
  rw [pack,List.flatMap_append,List.flatMap_cons]
  rfl

theorem erased {j n : Nat} {l r : Tape} {d k : Digit}
    (e : phase j=4) (h : bit d n k=true) :
    let v := l++d::r
    let next := j+(layer v n).length
    let z := (layer v n).set (cut l n k) false
    (layer v n)[cut l n k]?=some true ∧
    (∃x,line source x j=z) ∧
    ∀x,line source x j=z →
      Fifo.Gear.field x (next+cut l (n+1) (k+1))=some false ∧
      ∀m,(line source x (trail l r d n j m)).length+5*(m/3+1)≤
        (layer v (n+1+m)).length := by
  refine ⟨mark.trans (congrArg some h),⟨_,(Fifo.Spool.restart _ _ 0).1⟩,?_⟩
  intro x z
  have f := future e h z
  have t := removed (l:=l) (r:=r) (d:=d) (n:=n) (k:=k+1)
  obtain ⟨u,_⟩ := List.getElem?_eq_some_iff.mp t
  refine ⟨(Fifo.Gear.peek (f 0).2 _ u).trans t,?_⟩
  intro m
  rw [(f m).2]
  exact gap _

variable (c : Port) (x y : Word) {l r : Tape} {d : Digit}

theorem essential (e : c.accept x=false) (g : c.code x y=raw (pack (l++d::r)))
    (n : Nat) (k : Digit) (h : bit d n k=true) :
    let v := pack (l++d::r)
    let t := sweep c x y v n
    let j := action c x y v l.length n k
    let next := action c x y v l.length (n+1) (k+1)
    let page := line source (Weft.seed c.task x y) t
    let edited := page.set (width l.length n+localAt n k) false
    Seen c x y j k true ∧ Seen c x y next (k+1) true ∧
    page[width l.length n+localAt n k]?=some true ∧
    (∃z,line source z t=edited) ∧
    ∀z,line source z t=edited →
      Fifo.Gear.field z next=some false ∧
      ∀m,(line source z (trail (pack l) (suffix d r) d n t m)).length+5*(m/3+1)≤
        (layer v (n+1+m)).length := by
  have f := pulses c x y e g n k
  have u := pulses c x y e g (n+1) (k+1)
  rw [h] at f
  rw [rotation,h] at u
  refine ⟨f,u,?_⟩
  have a := turn (initial _ _ _ e g) n
  have z := erased (l:=pack l) (r:=suffix d r) a.1 h
  dsimp only [action,rank,sweep] at z ⊢
  rw [cut,cut,packed,packed,←split] at z
  rw [a.2,time]
  exact z

theorem chosen (d : Digit) (n : Nat) :
    bit d n (d+clock n)=true ∧ bit d n (d+clock n+1)=false ∧
      bit d n (d+clock n+2)=false := by
  have p (a : Digit) :
      decide (a=a)=true ∧ decide (a=a+1)=false ∧ decide (a=a+2)=false := by
    clear d n
    decide +revert
  exact p _

end Rule30.ForwardLoom.Bobbin.Trit
