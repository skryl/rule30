import Rule30.BobbinStationEdit
import Rule30.ForwardLoomBobbinExactResult

/-!
Eight selected high commands in one five-rule FIFO. Two operands flow
through six NANDs. The four middle gates each use an earlier physical
write, after a reset and a remote read. The trace is a projection.
No claim is made about the queue commands between the selected highs.
-/
namespace Rule30.Quad.Command.BobbinStation
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Action (Gate nand)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def gates : List Gate :=
  [nand 0 1,nand 2 0,nand 3 0,nand 4 1,nand 5 1,nand 6 6]

def tape (p q : Bool) := Exact.install Exact.verdict [p,q] gates
def high (p q : Bool) := Exact.date Exact.verdict [p,q] gates

def samples (n : Nat) (f : Nat → Row) : Word :=
  [f 8 1,f 552 1,f 5992 1,f 20136 1,f 37816 1,f 57400 1,f 78072 1,
   f (report n) 6]

variable (n : Nat) (p q : Bool)

theorem width (b c : Bool) : (tape p q).length=(tape b c).length :=
  Exact.sameWidth _ _ _ _ _ rfl rfl

theorem verdict : (∃ t,line ForwardLoom.Bobbin.source (tape p q) t=[]) ↔ (p && q)=true := by
  rw [tape,Exact.decision]
  exact iff_of_eq (congrArg (fun b => b=true)
    (show Exact.outcome [p,q] gates=(p && q) by cases p <;> cases q <;> rfl))

theorem endSite : run (input n p q) (report n) 6=(p && q) := by
  have h : Input (input n p q) (supply (extend script n)) true := (entry _ _).1
  have e : Op.erase∉extend script n := by simp [extend,clean,waits,List.mem_replicate]
  have a : (extend script n).length*272=report n := by
    rw [extend,List.length_append,waits,List.length_replicate,count,report]
    omega
  have b := (alarm h e (report n)).symm.trans (observes n p q (report n))
  rw [a,and_iff_right rfl,and_iff_right rfl] at b
  exact Bool.eq_iff_iff.mpr b

theorem trace :
    samples n (run (input n p q))=Action.result [p,q] gates := by
  obtain ⟨hp,hq,_,_,a⟩ := inputs n p q
  obtain ⟨_,_,_,b,_,_,_,c,_,_,_,d,_,_,_,e⟩ := reload n p q
  rw [samples,hp,hq,a,b,c,d,e,endSite]
  cases p <;> cases q <;> rfl

theorem selected (i : Fin 8) :
    let d := (samples n (run (input n p q)))[i.val]'(by show i.val<8;exact i.isLt)
    let t := high p q i.val
    Fifo.phase t=Exact.phaseOf d ∧ ∃ys,line ForwardLoom.Bobbin.source (tape p q) t=true::ys ∧
      line ForwardLoom.Bobbin.source (tape p q) (t+1)=ys++Exact.mark d := by
  have w := congrArg (fun a : Word => a[i.val]?) (trace n p q)
  dsimp only at w
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem i.isLt,Option.some.injEq] at w
  rw [w]
  exact Exact.generated _ _ _ _ i.isLt

theorem chronological (i j : Fin 8) (lt : i.val<j.val) :
    high p q i.val<high p q j.val := Exact.increasing _ _ _ _ _ lt j.isLt

theorem exactReport :
    (∃ t,line ForwardLoom.Bobbin.source (tape p q) t=[]) ↔ Pair.detector.eventually (input n p q) := by
  rw [verdict]
  constructor
  · intro h
    exact ⟨report n,(observes n p q _).mpr ⟨rfl,h⟩⟩
  rintro ⟨t,c⟩
  exact ((observes n p q t).mp c).2

theorem growing (t : Nat) :
    Rightmost (run (input n p q) t) (fun _ => false) (62+↑t) := by
  have s : Compact.Suffix (input n p q) 1 (Pair.entry p q) := (entry _ _).2
  have a : Compact.Last (Pair.entry p q) 61 := (Pair.indefinite p q 0).2.2
  have h : Rightmost (input n p q) (fun _ => false) 62 := by
    constructor
    · change input n p q (1+↑(61:Nat))≠false
      rw [←s,a.1]
      decide
    intro i hi
    rw [show i=1+↑(i-1).toNat by omega,←s,a.2 _ (by omega)]
  have z (m : Nat) : run (fun _ => false) m=(fun _ => false) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [run,ih];rfl
  have y := h.after t
  rw [z] at y
  exact y

end Rule30.Quad.Command.BobbinStation
