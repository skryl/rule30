import Rule30.ForwardLoomSeamWindow
import Rule30.WatchedEncoding

/-! The alarm does not need the archived bits in the east.
At a reached free boundary one may replace every site from
14 onward before continuing the ordinary orbit. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def LeftOf (x y : Row) (k : Int) := ∀i≤k,x i=y i

theorem LeftOf.propagate {x y : Row} {k : Int}
    (a : LeftOf x y k) (t : Nat) : LeftOf (run x t) (run y t) (k-t) := by
  induction t with
  | zero => simpa [run]
  | succ t ih =>
    intro i h
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem fill {x : Row} {r : Nat} {v : Word} {q : Bool}
    (a : LeftOf x (machine v r) 13) (h : Holds r q) (m : Nat) :
    ∃y,Holds y q ∧ LeftOf x (machine v y) (13+m) := by
  let w := List.ofFn fun j : Fin (13+m) => x (1+j.val)
  let y := pack w
  have f (j : Nat) (l : j<13+m) : y.testBit j=x (1+↑j) := by
    rw [show y=pack w by rfl,pack_bit,List.getElem?_eq_getElem (by simp [w,l])]
    simp [w]
  have d : Match y r 13 := by
    intro i l
    rw [f _ (by omega),a _ (by omega)]
    exact Watched.Control.right _ _ _
  refine ⟨y,?_,?_⟩
  · have p : y%8192=r%8192 := d.clip
    rw [Holds,inside,p];exact h
  intro i l
  by_cases e : i≤0
  · rw [a _ (by omega),machine,machine,cell,cell,build,build,if_pos e,if_pos e]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [machine,cell,Watched.Control.right,f j (by omega)]

def Dated (x : Row) : Option Nat → Prop
  | some i => Sent x (date i) ∧ Missing x (10*i+10) ∧ firstGap x (date i)
  | none => ¬alarm.eventually x ∧ (∀j,beat x j=true) ∧ ¬doubleLow x

theorem comparable {v : Word} {q : Bool} {r : Nat} (h : Holds r (!q)) :
    Dated (machine v r) (first q v) := by
  have c : Clocked (machine v r) := clock_from _ (cadence _)
  have g := respond v h
  cases e : first q v <;> rw [e] at g
  · obtain ⟨z,w,f⟩ := g
    have a := mt f.eventual.mp w.silent
    refine ⟨a,c.intact a,?_⟩
    rintro ⟨j,p⟩
    exact Bool.false_ne_true ((adjacent p).symm.trans (c.intact a _))
  rename_i i
  change Sent _ (date i) at g
  refine ⟨g,?_⟩
  rw [show date i=2*(10*i+10) by unfold date shift;omega] at g ⊢
  exact c.both g.1

end Rule30.ForwardLoom.Seam
