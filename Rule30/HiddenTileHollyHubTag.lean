import Rule30.HiddenTileHollyHubClock

/-! The enable bit alone can run a cyclic tag controller whose
appendants are empty or 001. The physical pin is high precisely
when the triple 001 is issued. -/
namespace Rule30.HiddenTile.Holly.Home.Hub
open Ivy.Fifo (Word line takeOne cursor)

def short (u : Word) := u=[] ∨ u=[false,false,true]
def Small (p : CTS.Program) := ∀k,short (Ivy.Fifo.table p k)
def tagOp (u : Word) : Op := ⟨decide (u=[false,false,true]),false⟩
def control (p : CTS.Program) : Program := fun k => tagOp (Ivy.Fifo.table p k)
def allowed (w : Word) := w=[] ∨ w=[true] ∨ w=[false,true] ∨ w=[false,false,true]
def Loaded (x : Row) (p : CTS.Program) (w : Word) :=
  Ready x (control p) 0 (Queue.input w)

variable {x : Row} {p : CTS.Program} {w u : Word}

theorem allowed.stays (h : allowed w) (g : short u) : allowed (takeOne u w) := by
  rcases g with rfl|rfl <;> rcases h with rfl|rfl|rfl|rfl <;> simp [takeOne,allowed]

theorem always (h : Small p) (g : allowed w) : Queue.Fits p w := by
  have a (k : Nat) : allowed (line p w k) := by
    induction k with
    | zero => exact g
    | succ k ih => rw [Ivy.Fifo.tick];exact ih.stays (h k)
  intro k
  rw [Queue.classify]
  rcases a k with q|q|q|q <;> simp [q]

theorem transitions (i : Value) (a : short u) (b : Queue.fits (takeOne u (Queue.tape i))) :
    next (tagOp u) i=Queue.input (takeOne u (Queue.tape i)) := by
  rcases a with rfl|rfl <;> revert b <;> unfold Queue.fits <;> decide +revert +kernel

theorem stateAt (h : Small p) (g : Queue.Fits p w) (k : Nat) :
    state (maps (control p)) 0 (Queue.input w) k=Queue.input (line p w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,Nat.zero_add,ih,maps,control,transitions _ (h k),g k,Ivy.Fifo.tick]
    rw [g k,←Ivy.Fifo.tick]
    exact g _

theorem cyclic (p : CTS.Program) : Repeats (control p) 0 p.size := by
  refine ⟨p.positive,fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  rw [control,control,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem installation (p : CTS.Program) : ∃e : Encoding,∀w,Loaded (e.row w) p w :=
  periodic (cyclic p)

theorem Loaded.pin (z : Loaded x p w) (h : Small p) (g : Queue.Fits p w) (k : Nat) :
    Hub.pin x k=true ↔ Ivy.Fifo.table p k=[false,false,true] ∧ line p w k=[true] := by
  rw [Ready.arrival z,stateAt h g,Nat.zero_add,control,tagOp,item,live]
  have e : Queue.input (line p w k)=0 ↔ line p w k=[true] := by
    rw [←g k,Queue.tape.round]
    generalize Queue.input (line p w k) = i
    decide +revert +kernel
  simp [e]

theorem Loaded.raw (z : Loaded x p w) (h : Small p) (g : Queue.Fits p w) (k : Nat) :
    head x k=(line p w k).head?.getD false ∧
    waiting x k=(line p w k)[1]?.getD false ∧ pending x k=(line p w k)[2]?.getD false := by
  have a := Ready.digits z k
  rw [stateAt h g,first,second,third,(g k).bits.1,(g k).bits.2.1,(g k).bits.2.2,
    Bool.not_not] at a
  exact a

theorem Loaded.vertical (z : Loaded x p w) (h : Small p) (g : Queue.Fits p w) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  simp only [Ready.vertical z,stateAt h g,(g _).empty]

theorem Loaded.spatial (z : Loaded x p w) (h : Small p) (g : Queue.Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  simp only [Ready.spatial z,stateAt h g,(g _).empty]

theorem Loaded.forever (z : Loaded x p w) (h : Small p) (g : Queue.Fits p w)
    (l : ∀k,line p w k≠[]) (t : Nat) : run x (t+period*p.size) sensor=run x t sensor := by
  apply Ready.forever z (cyclic p) _ t
  intro k
  rw [stateAt h g,ne_eq,(g k).empty]
  exact l k

end Rule30.HiddenTile.Holly.Home.Hub
