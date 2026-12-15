import Rule30.Quad.GliderGuardWord
import Rule30.Quad.GliderChoiceUndo
import Rule30.Quad.GliderEchoWait

/-! A physical write controls the very next timing decision. The
experiment reinstating the selected bit is separate from the run. -/
namespace Rule30.Quad.Glider.Guard
open Ruler (frame add)
open Packet Choice

def ray (n : Nat) := bus 0 (2*n)
def launchAt (w : Program) (n : Nat) := stamp (code w) false (2*n)+2114

def undoAt (w : Program) (n : Nat) :=
  undo (frame (seed w) (launchAt w n)) (ray n) (opcode w n).check

theorem launchRead (w : Program) (n : Nat) :
    Read (frame (seed w) (launchAt w n)) (ray n) (opcode w n).check
      true false (drop (code w) (2*n+1)) := by
  have h := (start w).read (2*n)
  rw [first] at h
  exact h

theorem single (w : Program) (n : Nat) :
    let x := frame (seed w) (launchAt w n+34)
    let y := undoAt w n
    let j := address (ray n) (opcode w n).check
    x j=(opcode w n).check ∧ y j=(!(opcode w n).check) ∧
    (∀ k,k≠j → y k=x k) ∧ frame x 1 (j-1)=true ∧ frame y 1 (j-1)=false := by
  have h := launchRead w n
  obtain ⟨a,b,c,_,_,_,_⟩ := h.chooseTime
  dsimp only
  rw [add]
  refine ⟨a.selected.2.1.trans (by cases (opcode w n).check <;> decide),
    b.trans a.selected.1,?_,by rw [←add];exact a.reply,c⟩
  intro k e
  exact if_neg e

def span (p v : Bool) := cost p+cost (p ^^ v)

theorem time_cost (o : Op) :
    (span o.check o.vary : Int)=14222+46*o.delta ∧
    (span (!o.check) o.vary : Int)=14222-46*o.delta := by
  cases o <;> decide

theorem next (w : Program) (n : Nat) :
    let x := frame (seed w) (launchAt w n+34)
    let y := undoAt w n
    let o := opcode w n
    let j := site 0 (2*(n+1))
    let s := drop (code w) (2*(n+1))
    Machine (frame x (span o.check o.vary-2148)) j (o.check ^^ o.vary) s ∧
    Machine (frame y (span (!o.check) o.vary-2148)) j ((!o.check) ^^ o.vary) s := by
  obtain ⟨_,_,_,_,_,a,b⟩ := (launchRead w n).chooseTime
  have f (q : Bool) :
      choose (drop (code w) (2*n+1) 0) q=(q ^^ (opcode w n).vary) := by
    rw [drop,Nat.add_zero,code,show (2*n+1)/2=n by omega,Op.card,if_neg (by omega)]
    cases (opcode w n).vary <;> cases q <;> decide
  have g := a.step.2
  have z := b.step.2
  dsimp only at g z ⊢
  rw [←add,f,drop_add,show ray n-6513-9266=site 0 (2*(n+1)) by unfold ray bus site;omega,
    show 2*n+1+1=2*(n+1) by omega] at g z
  rw [add (seed w) _ 34,←add _ 34]
  unfold undoAt
  constructor
  · rw [show 34+(span (opcode w n).check (opcode w n).vary-2148) =
      4974+46*(!(opcode w n).check).toNat+cost ((opcode w n).check ^^ (opcode w n).vary)
      by unfold span cost;omega]
    exact g
  rw [show span (!(opcode w n).check) (opcode w n).vary-2148 =
    4940+46*(opcode w n).check.toNat+cost ((!(opcode w n).check) ^^ (opcode w n).vary)
    by unfold span cost;rw [Bool.not_not];omega]
  exact z

theorem before {x : Row} {j : Int} {q : Bool} {s : Choice.Stream}
    (h : Machine x j q s) (t : Nat) (e : t≤2114) (phase : (2+t)%46=34) :
    frame x t (j-2753-29)=false := by
  have a := h.tape.head
  have v : Table.Port x (j-2753+2753) q := by rw [Int.sub_add_cancel];exact h.port
  have g := (Choice.instruction (d:=s 0) a.front.read v).1
  have z : Table.Stable x (j-5506+↑data.width) 0 t := by
    rw [data,Kind.width,show j-5506+↑(2753:Nat)=j-2753 by omega]
    exact fun k z => g _ (by omega)
  exact Echo.hold (a.memory.wait z (by decide)) phase

end Rule30.Quad.Glider.Guard
