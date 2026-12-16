import Rule30.PentaSwitchData
import Rule30.PentaNeedleRun

/-! The first generated bit controls which command supplies
the second generated singleton. On high the CTS returns to the
same singleton after six more commands. -/
namespace Rule30.Penta.Switch
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def input (b : Bool) : Word := [!b,b]
def program (p : Bool) : CTS.Program where
  size := 6
  positive := by decide
  rules i := match i.val with
    | 0 => [false,true]
    | 1 => [true,true]
    | 2 => [false]
    | 3 => [true]
    | 4 => [p]
    | _ => [false,false,false,false,false,true]

def initial (p b : Bool) := CTS.initial (program p) (input b)
def tape (p b : Bool) := line (program p) (input b)

/-- Toggle only the current head in the state after two commands. -/
def redirected (p b f : Bool) :=
  { iterateSource CTS.next (initial p b) 2 with tape := [b ^^ f,true] }

theorem switch (p b f : Bool) :
    redirected p b f=iterateSource CTS.next (initial p (b ^^ f)) 2 := by
  cases p <;> cases b <;> cases f <;> rfl

theorem born (p b : Bool) :
    tape p b 2=[b,true] ∧ tape p b 3=([true]++if b then [false] else []) ∧
    tape p b 4=(if b then [false,true] else [true]) ∧ tape p b 5=[output p b] := by
  cases p <;> cases b <;> decide +kernel

theorem active (p b : Bool) (i : Fin 6) :
    tape p b i.val≠[] ∧ i.val+(tape p b i.val).length≤6 :=
  (show ∀p b : Bool,∀i : Fin 6,tape p b i.val≠[] ∧
    i.val+(tape p b i.val).length≤6 by decide +kernel) p b i

theorem loop {p b : Bool} (h : output p b=true) (n : Nat) :
    iterateSource CTS.next (initial p b) (n+11)=
      iterateSource CTS.next (initial p b) (n+5) := by
  cases p <;> cases b <;> first | rfl | contradiction

theorem live {p b : Bool} (h : output p b=true) (n : Nat) :
    ¬CTS.halted (iterateSource CTS.next (initial p b) n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n<11
    · exact (show ∀p b : Bool,output p b=true → ∀i : Fin 11,
        tape p b i.val≠[] by decide +kernel) p b h ⟨n,e⟩
    obtain ⟨j,rfl⟩ : ∃j,n=j+11 := ⟨n-11,by omega⟩
    rw [loop h]
    exact ih _ (by omega)

theorem halts (p b : Bool) :
    Halts CTS.next CTS.halted (initial p b) ↔ output p b=false := by
  cases e : output p b
  · refine iff_of_true ⟨6,?_⟩ rfl
    cases p <;> cases b <;> first | rfl | contradiction
  exact iff_of_false (fun ⟨n,h⟩ => live e n h) (by decide)

theorem redirectedHalts (p b f : Bool) :
    Halts CTS.next CTS.halted (redirected p b f) ↔ output p (b ^^ f)=false := by
  rw [switch]
  cases e : output p (b ^^ f)
  · refine iff_of_true ⟨4,?_⟩ rfl
    cases p <;> cases b <;> cases f <;> first | rfl | contradiction
  exact iff_of_false (fun ⟨n,h⟩ => live e (n+2) h) (by decide)

end Rule30.Penta.Switch
