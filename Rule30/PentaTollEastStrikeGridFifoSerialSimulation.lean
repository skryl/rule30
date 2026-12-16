import Rule30.PentaTollEastStrikeGridFifoSerialGrid
import Rule30.PentaTollEastStrikeGridFifoSerialFixed
import Rule30.PentaTollEastStrikeGridFifoDeadline

/-! A conventional Simulation, including all ticks between source sweeps.
Each initial word supplies one optional state bit and a literal payload.
The same two backgrounds and the same stationary detector work for
every payload with the chosen fixed table. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Grid
open Relay (Rule Instruction)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 720

theorem sum (m n : Machine) :
    (m.thenDo n).memory.width=m.memory.width+n.memory.width := rfl

theorem registers (f : Rule) :
    (machine f).memory.width=6291459 := by
  rw [machine,sum,sum,stage,stage,stage,Window.width,Window.width,Window.width,
    width,width,width]

def state (f : Rule) (w : Word) := Relay.stored (program f) (some (w.headD false)) (seed f w)

theorem packetAt (f : Rule) (w : Word) (k : Nat) :
    row f w k 5=(state f w k).isSome ∧ row f w k 7=(state f w k).getD false := by
  rw [state,row,raw,mounted]
  exact Relay.registers (repeats f) _ _ k

theorem stopped (f : Rule) (w : Word) (k : Nat) :
    halted (tape f w k) ↔ state f w k=none := by
  rw [halted,(physical f w k).lookup 5,show (↑(5:Nat):Int)=5 by decide,(packetAt f w k).1]
  cases state f w k <;> simp

theorem exactTimes (f : Rule) (w : Word) (t : Nat) :
    Plate.alarm.fires (run (seed f w) t) ↔
      ∃k,t=524288*k+69537 ∧ halted (tape f w (k/3)) := by
  simp only [stopped,state]
  rw [mounted]
  exact Relay.exactTimes (repeats f) _ _ t

theorem listener (f : Rule) (w : Word) (j t : Nat) (e : halted (tape f w j))
    (l : 1572864*j≤t) :
    ∃v,t≤v ∧ v<t+524288 ∧ Plate.alarm.fires (run (seed f w) v) := by
  rw [stopped,state,mounted] at e
  rw [mounted]
  exact Relay.listener (repeats f) _ _ j t e (by omega)

theorem relative (f : Rule) (w : Word) (j t : Nat) :
    Plate.alarm.fires (run (row f w j) t) ↔
      ∃k,524288*(3*j)+t=524288*k+69537 ∧ halted (tape f w (k/3)) := by
  rw [row,raw,←run_add,exactTimes]

def simulation (f : Rule) : Simulation (machine f).step halted Plate.alarm where
  Rel v x := ∃w k,v=tape f w k ∧ x=row f w k
  finish := by
    rintro _ _ ⟨w,k,rfl,rfl⟩ e
    refine ⟨69537,(relative f w k _).mpr ⟨3*k,rfl,?_⟩⟩
    rw [show 3*k/3=k by omega]
    exact e
  advance := by
    rintro _ _ ⟨w,k,rfl,rfl⟩ e
    refine ⟨1572864,by decide,⟨w,k+1,(more f w k).symm,?_⟩,?_⟩
    · rw [row,row,raw,raw,←run_add,show 524288*(3*k)+1572864=524288*(3*(k+1)) by omega]
    intro t l h
    obtain ⟨j,u,v⟩ := (relative f w k _).mp h
    rw [show j/3=k by omega] at v
    exact e v

theorem init (f : Rule) (w : Word) :
    (simulation f).Rel (initial w) (seed f w) := ⟨w,0,rfl,rfl⟩

theorem correct (f : Rule) (w : Word) :
    Halts (machine f).step halted (initial w) ↔ Plate.alarm.eventually (seed f w) :=
  (simulation f).correct (init f w)

theorem recurring (f : Rule) (w : Word) :
    Halts (machine f).step halted (initial w) ↔
      ∀t,∃v,t≤v ∧ Plate.alarm.fires (run (seed f w) v) := by
  constructor
  · rintro ⟨j,e⟩ t
    obtain ⟨v,l,_,a⟩ := listener f w j (1572864*j+t) e (by omega)
    exact ⟨v,by omega,a⟩
  intro h
  obtain ⟨v,_,a⟩ := h 0
  exact (correct f w).mpr ⟨v,a⟩

theorem outside {α : Type} {z : Spool.Job α} (f : Rule) (w : Word)
    (e : Halts (machine f).step halted (initial w)) (h : z.Valid) :
    ¬Warm.Matches z (seed f w) := by
  intro a
  obtain ⟨v,l,b⟩ := (recurring f w).mp e (524288*z.size)
  exact Nat.not_lt_of_le l (Deadline.cutoff h a b)

/-- The two behaviours coexist under one fixed table on inputs
differing only at site 7. This test branches on the initial bit. -/
def branch : Rule := fun a _ => if a then none else some false

theorem live (u : Word) (j : Nat) : state branch (false::u) j=some false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state]
    have a := Relay.update (x:=seed branch (false::u)) (p:=program branch) (j:=j)
      (b:=some false) false ih
    exact a

theorem grows (u : Word) (j : Nat) :
    (tape branch (false::u) j).length=9+u.length+1572864*j ∧
    ¬Plate.alarm.eventually (seed branch (false::u)) := by
  refine ⟨length _ _ _,?_⟩
  intro a
  obtain ⟨j,h⟩ := (correct _ _).mpr a
  have := (stopped branch (false::u) j).mp h
  rw [live] at this
  contradiction

theorem dies (u : Word) :
    ∀t,∃v,t≤v ∧ Plate.alarm.fires (run (seed branch (true::u)) v) := by
  apply (recurring _ _).mp
  refine ⟨1,(stopped branch (true::u) 1).mpr ?_⟩
  exact Relay.update (x:=seed branch (true::u)) (p:=program branch) (j:=0)
    (b:=some true) true rfl

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Grid
