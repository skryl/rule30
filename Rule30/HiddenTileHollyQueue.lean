import Rule30.HiddenTileHollyClock
import Rule30.HiddenTileIvyTape

/-! Eight whole tapes. Pad the right end with zeros and invert
the first digit. A final one distinguishes the original length. -/
namespace Rule30.HiddenTile.Holly.Home.Queue

open Ivy.Fifo (Word line takeOne cursor)
open CTS (Program)

def digits (w : Word) := [!(w[0]?.getD false),w[1]?.getD false,w[2]?.getD false]
def input (w : Word) := codeValue (digits w)
def tape (i : Value) : Word :=
  [[true],[true,false,true],[true,true],[true,true,true],
   [],[false,false,true],[false,true],[false,true,true]][i.val]!
def fits (w : Word) := tape (input w)=w
def Fits (p : Program) (w : Word) := ∀k,fits (line p w k)
def feed (p : Program) : Feed := fun k i => input (takeOne (Ivy.Fifo.table p k) (tape i))
def Loaded (x : Row) (p : Program) (w : Word) := Aligned x (feed p) 0 (input w)
def prepare (e : Encoding) : Encoding := {e with data := fun w => e.data (digits w)}
def Empty (p : Program) (w : Word) (k : Nat) := line p w k=[]

variable {p : Program} {w : Word} {k : Nat} {x : Row}

theorem tape.round (i : Value) : input (tape i)=i := by decide +revert +kernel

theorem classify (w : Word) :
    fits w ↔ w=[] ∨ w=[true] ∨ w=[false,true] ∨ w=[true,true] ∨
      w=[false,false,true] ∨ w=[false,true,true] ∨ w=[true,false,true] ∨
      w=[true,true,true] := by
  constructor
  · intro g
    rw [←g]
    generalize input w=i
    decide +revert +kernel
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

theorem fits.empty (g : fits w) : input w=4 ↔ w=[] := by
  constructor
  · intro h
    rw [←g,h]
    rfl
  rintro rfl
  rfl

theorem fits.bits (g : fits w) :
    (input w).val.testBit 2=(!(w.head?.getD false)) ∧
    (input w).val.testBit 1=w[1]?.getD false ∧ (input w).val.testBit 0=w[2]?.getD false := by
  rw [←g,tape.round]
  generalize input w=i
  decide +revert +kernel

theorem cyclic (p : Program) : Repeats (feed p) 0 p.size := by
  refine ⟨p.positive,fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  funext i
  rw [feed,feed,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem stateAt (g : Fits p w) (k : Nat) :
    state (feed p) 0 (input w) k=input (line p w k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,Nat.zero_add,ih,feed,g k,Ivy.Fifo.tick]

theorem installation (p : Program) : ∃e : Encoding,∀w,Loaded (e.row w) p w := by
  obtain ⟨a,d,l,_,q⟩ := recurring (cyclic p)
  exact ⟨prepare (install (feed p) a d l),fun w => q (digits w)⟩

theorem Loaded.raw (h : Loaded x p w) (g : Fits p w) (k : Nat) :
    run x (period*k) 4=(!((line p w k).head?.getD false)) ∧
    run x (period*k) 6=(line p w k)[1]?.getD false ∧
    run x (period*k) 7=(line p w k)[2]?.getD false := by
  have e := Aligned.stored h k
  rw [stateAt g] at e
  exact ⟨e.1.trans (g k).bits.1,e.2.1.trans (g k).bits.2.1,e.2.2.trans (g k).bits.2.2⟩

theorem Loaded.action (h : Loaded x p w) (g : Fits p w) (k : Nat) {b : Bool} {u : Word}
    (e : line p w k=b::u) :
    line p w (k+1)=if run x (period*k) 4 then u else u++Ivy.Fifo.table p k := by
  rw [Ivy.Fifo.tick,e,(h.raw g k).1,e]
  cases b <;> rfl

theorem Loaded.seen (h : Loaded x p w) (g : Fits p w) (t : Nat) :
    run x t sensor≠rhythm (feed p) t ↔ t%period=1291 ∧ line p w (t/period)=[] := by
  rw [Aligned.trace h,stateAt g,(g _).empty]

theorem Loaded.forever (h : Loaded x p w) (g : Fits p w) (a : ∀k,line p w k≠[]) (t : Nat) :
    run x (t+period*p.size) sensor=run x t sensor := by
  apply Aligned.forever h (cyclic p) _ t
  intro k
  rw [stateAt g,ne_eq,(g k).empty]
  exact a k

theorem Loaded.halts (h : Loaded x p w) (g : Fits p w)
    (a : ∀j,j<k → line p w j≠[]) (b : line p w k=[]) : Break x (feed p) k := by
  apply Aligned.halts h
  · intro u l
    rw [stateAt g,ne_eq,(g u).empty]
    exact a _ l
  rw [stateAt g,(g k).empty]
  exact b

end Rule30.HiddenTile.Holly.Home.Queue
