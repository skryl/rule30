import Rule30.PentaLogicData
import Rule30.PentaNeedleRun

/-! The inputs are the unencoded word ab1. Generation one is a
zero per high input followed by a one. Its length decides which
appendant supplies the singleton at command five. -/
namespace Rule30.Penta.Logic
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def input (a b : Bool) : Word := [a,b,true]
def program (p : Bool) : CTS.Program where
  size := 6
  positive := by decide
  rules i := match i.val with
    | 0 => [false]
    | 1 => [false]
    | 2 => [true]
    | 3 => [false,!p]
    | 4 => [false]
    | _ => [false,false,false,false,false,true]

def initial (p a b : Bool) := CTS.initial (program p) (input a b)
def tape (p a b : Bool) := line (program p) (input a b)

theorem born (p a b : Bool) :
    tape p a b 3=List.replicate (a.toNat+b.toNat) false++[true] ∧
    tape p a b 5=[output p a b] := by
  cases p <;> cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem active (p a b : Bool) (i : Fin 6) :
    tape p a b i.val≠[] ∧ i.val+(tape p a b i.val).length≤6 :=
  (show ∀p a b : Bool,∀i : Fin 6,tape p a b i.val≠[] ∧
    i.val+(tape p a b i.val).length≤6 by decide +kernel) p a b i

theorem loop {p a b : Bool} (h : output p a b=true) (n : Nat) :
    iterateSource CTS.next (initial p a b) (n+11)=
      iterateSource CTS.next (initial p a b) (n+5) := by
  cases p <;> cases a <;> cases b <;> first | rfl | contradiction

theorem live {p a b : Bool} (h : output p a b=true) (n : Nat) :
    ¬CTS.halted (iterateSource CTS.next (initial p a b) n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n<11
    · exact (show ∀p a b : Bool,output p a b=true → ∀i : Fin 11,
        tape p a b i.val≠[] by decide +kernel) p a b h ⟨n,e⟩
    obtain ⟨j,rfl⟩ : ∃j,n=j+11 := ⟨n-11,by omega⟩
    rw [loop h]
    exact ih _ (by omega)

theorem halts (p a b : Bool) :
    Halts CTS.next CTS.halted (initial p a b) ↔ output p a b=false := by
  cases e : output p a b
  · refine iff_of_true ⟨6,?_⟩ rfl
    change tape p a b (5+1)=[]
    rw [tape,HiddenTile.Ivy.Fifo.tick,←tape,(born p a b).2,e]
    rfl
  exact iff_of_false (fun ⟨n,h⟩ => live e n h) (by decide)

end Rule30.Penta.Logic
