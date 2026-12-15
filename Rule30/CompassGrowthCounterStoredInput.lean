import Rule30.CompassGrowthCounterStoredRead

/-!
A single binary input map. The first field stores the table and
its initial label. The two remaining fields store the amounts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
open Pulse (Word)

variable {k : Nat} (p : Program k) (c : State k)

def input := Table.input (save p c)
def initial := Table.initial (program p) (save p c)

def choose (w : Word) :=
  consult (Watched.pack (Pulse.parse w).1) fun _ f => Table.code (program f)

def merge (g : Word → Encoding) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := (g w).start w
  data w := (g w).data w

def code := merge choose

theorem encoded : choose (input p c)=Table.code (program p) := by
  rw [choose,input,Table.input,Pulse.parsed,Tally.digits_eq]
  exact used p c.pc _

theorem installed : Live p c (initial p c) :=
  Table.installed (program p) (save p c)

def blank (e : Encoding) : Encoding :=
  {e with left:=Watched.code.right,right:=Watched.code.right}

theorem exposed (g : Word → Encoding) (w : Word) :
    (merge g).row w=(blank (g w)).row w := rfl

theorem unwrap {j : Nat} (f : Program j) : blank (Table.code f)=Table.code f := rfl

theorem prepare : code.row (input p c)=(initial p c).data := by
  rw [code,exposed,encoded,unwrap,input,Table.prepare]
  rfl

def start (w : Word) : Window :=
  ⟨code.row w,(-code.start w).toNat⟩

theorem started : start (input p c)=initial p c := by
  rw [start,prepare]
  have e : code.start (input p c)= -↑(initial p c).bound := by
    simp only [code,merge,encoded]
    simp only [Table.code,Table.encode,input,parsed,initial]
  simp [e]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
