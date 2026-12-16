import Rule30.CyclicScanHornRefeedLand

/-! A single reusable site on the b=true branch. Every visit in the hold interval gives the full bidirectional contract. Replacing the bit preserves the entire western supply. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

open HiddenTile.Ivy.Bud (Stored)

def quarter (j : Nat) := tick j+period
def Dock (x : Row) (p q j : Nat) (a : Bool) :=
  Stored x (supply (feed p q) (4*j+1)) 10 (box a)
def put (x : Row) (u : Bool) : Row := fun i => if i=7 then u else x i
def pending (x : Row) := [x 7,x 2,x 3,x 4]
def emitted (x : Row) := [x 2,x 7,x 3,x 4]
def payload (x : Row) := if x 7 then emitted x else []

variable {x : Row} {p q j : Nat} {a : Bool}

theorem arrive (g : Aligned x (feed p q) (4*j) (register a true)) :
    Dock (run x period) p q j a := by
  have h := g.ready
  rw [probe] at h
  exact contact h

theorem ordinary (g : Ready x p q a true) (l : 2≤j) (h : j<early p q) :
    Dock (run x (quarter j)) p q j a := by
  have z := g.here j
  rw [stored l h] at z
  rw [quarter,run_add]
  exact arrive z

theorem Dock.aligned (g : Dock x p q j a) :
    Aligned x (feed p q) (4*j+1) (portPhase a) := by
  cases a
  · exact g
  exact ⟨g.base,g.word.replace (by decide) (by decide)⟩

theorem Dock.read (g : Dock x p q j a) : x 7=a ∧ x 2=false ∧ x 3=false ∧ x 4=false := by
  have e : ∀i : Nat,i<10 → x i=(box a).testBit i := by
    intro i hi
    simpa only [Int.zero_add] using (g.word i hi).symm
  change x ↑(7:Nat)=a ∧ x ↑(2:Nat)=false ∧ x ↑(3:Nat)=false ∧ x ↑(4:Nat)=false
  rw [e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)]
  cases a <;> decide

theorem Dock.update (g : Dock x p q j a) (v : Bool) : Dock (put x v) p q j v := by
  constructor
  · intro i hi
    rw [put,if_neg (by omega),g.base _ hi]
  intro i hi
  have h : ∀u v : Bool,∀k : Fin 10,(box v).testBit k.val=
      if (0:Int)+↑k.val=7 then v else (box u).testBit k.val := by decide +kernel
  rw [put,h a v ⟨i,hi⟩,g.word i hi]

theorem untouched (x : Row) (v : Bool) :
    put x v 7=v ∧ ∀i,i≠7 → put x v i=x i :=
  ⟨if_pos rfl,fun _ h => if_neg h⟩

theorem Dock.same (g : Dock x p q j a) : put x a=x := by
  funext i
  by_cases h : i=7
  · rw [h,(untouched x a).1,g.read.1]
  exact (untouched x a).2 i h

end Rule30.CyclicScan.Horn.Refeed
