import Rule30.PentaTollTerminal

/-! A family with unbounded first report time and the same
electrical silence on the other single-bit input forever. Every
symbol before the final test regenerates the opposite pair. -/
namespace Rule30.Penta.Toll.Wait
open Rule30.Penta.Splice (op result)
open Rule30.Penta.Splice.Chime (Source)
open Rule30.HiddenTile.Holly.Home (period)
open Source (board)
set_option Elab.async false
variable {d : Bool} {n i k : Nat}

def index (n i : Nat) := i%(2*n+1)
def cmd (n i : Nat) := (decide (index n i=2*n),false)

def loop (n : Nat) : Source where
  tape := ⟨cmd n⟩
  r := 2*n+1
  loop := ⟨by omega,fun i _ => by
    change cmd n (i+(2*n+1))=cmd n i
    rw [cmd,cmd,index,index,Nat.add_mod_right]⟩
  test := fun a => a.1 && a.2

def patch (n : Nat) (d : Bool) := board (loop n) d

theorem limit (n i : Nat) : index n i≤2*n :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem below (g : k≤2*n) : index n k=k := Nat.mod_eq_of_lt (by omega)

theorem transition (n i : Nat) :
    index n (i+1)=if index n i=2*n then 0 else index n i+1 := by
  have a := limit n i
  rw [index,←Nat.mod_add_mod]
  change (index n i+1)%(2*n+1)=_
  by_cases h : index n i=2*n
  · rw [if_pos h,h,Nat.mod_self]
  rw [if_neg h,Nat.mod_eq_of_lt (by omega)]

theorem state (n : Nat) (d : Bool) (i : Nat) : (loop n).tape.stateAt d i=
    if index n i%2=0 then d else !d := by
  induction i with
  | zero => rw [below (by omega)];rfl
  | succ i ih =>
    rw [Splice.Tape.stateAt,ih,transition]
    change op (decide (index n i=2*n)) false _=_
    by_cases e : index n i=2*n
    · simp [op,result,e]
    by_cases l : index n i%2=0
    · simp [op,result,e,l,show (index n i+1)%2≠0 by omega]
    simp [op,result,e,l,show (index n i+1)%2=0 by omega]

theorem signal (n : Nat) (d : Bool) (i : Nat) :
    (loop n).ring d i=true ↔ index n i=2*n ∧ d=true := by
  change (decide (index n i=2*n) && (false || (loop n).tape.stateAt d i))=true ↔ _
  rw [state,Bool.and_eq_true,Bool.false_or,decide_eq_true_eq]
  by_cases h : index n i=2*n
  · rw [if_pos (by omega)]
  simp [h]

theorem running (n : Nat) (d : Bool) : (loop n).Clear d (2*n) := by
  intro k l
  apply Bool.eq_false_iff.mpr
  unfold Ne
  rw [signal,below (by omega)]
  omega

theorem never (n i : Nat) : (loop n).Clear false i := by
  intro k _
  apply Bool.eq_false_iff.mpr
  unfold Ne
  simp only [signal,Bool.false_eq_true,and_false,not_false_eq_true]

theorem closes (n : Nat) (d : Bool) (k : Nat) :
    CTS.halted ((loop n).atStep d (2*(k+1))) ↔ 2*n≤k ∧ d=true := by
  rw [Splice.Chime.Source.empty]
  constructor
  · rintro ⟨j,l,h⟩
    obtain ⟨g,q⟩ := (signal ..).mp h
    exact ⟨by by_cases e : j≤2*n;rw [below e] at g;omega;omega,q⟩
  rintro ⟨h,q⟩
  exact ⟨2*n,by omega,(signal ..).mpr ⟨below (by omega),q⟩⟩

theorem reports (n : Nat) (d : Bool) (t : Nat) :
    plate.fires (run (patch n d) t) ↔ ∃k,t=anchor k ∧ 2*n≤k ∧ d=true := by
  rw [patch,Source.spatial]
  simp only [closes]

end Rule30.Penta.Toll.Wait
