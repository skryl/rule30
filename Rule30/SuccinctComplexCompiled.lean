import Rule30.SuccinctComplexEnd
import Rule30.SuccinctComplexPrinter

/-!
End-to-end quantified formula compiler. No assumption about an
externally supplied address generator is needed. The two binary
strings describe the full raw patch with blank tails. The slot
selector uses 5+2r bits for a matrix of binary depth r.
-/
namespace Rule30.Succinct.Complex.Nor.QBF
open Complexity Complexity.Packed
open Balanced (Control Slot)
open Symbolic (Move play)
open Pulse.Five (Formula)
open Two.Barrington (rank)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] Rule30.run

def controls (n : Nat) : List (Control (Fin n)) :=
  .fixed :: (List.ofFn (fun i : Fin n => i)).flatMap
    (fun i => [.test i false,.test i true])

def choices {n : Nat} (c : Control (Fin n)) : List (Option (Slot (Fin n))) :=
  [some (c,.idle),some (c,.A),some (c,.B),some (c,.C)]

def states (n : Nat) := none :: (controls n).flatMap choices

theorem all (n : Nat) : ∀x,x∈states n := by
  rintro (_|⟨c,j⟩)
  · exact List.mem_cons_self
  have h : c∈controls n := by
    cases c with
    | fixed => exact List.mem_cons_self
    | test i b =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,by cases b <;> simp⟩
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,h,by cases j <;> simp [choices]⟩)

theorem stateCount (n : Nat) : (states n).length=8*n+5 := by
  rw [states,List.length_cons,Binary.uniform _ _ 4 (by intro; rfl),controls,List.length_cons,
    Binary.uniform _ _ 2 (by intro; rfl),List.length_ofFn]
  omega

variable {n : Nat} (f : Formula (Fin n)) (q : List (Move (Fin n)))

def slots := 5+2*rank f

theorem wide : 2^slots f=32*4^rank f := by
  rw [slots,Nat.pow_add,Nat.pow_mul]

theorem fitsSlots : (Low.sheet f).length≤2^slots f := by rw [wide];exact Low.seedBound f

def bits := 4*q.length+slots f+3

def program := Mux.circuit (states n) (Balanced.select (fun _=>false))
    (Low.sheet f) (slots f) (q.map Low.stage)
def output := Mux.pin (4*q.length+slots f) (8*n+5) (slots f) q.length
def size := Mux.gates (8*n+5) (slots f) q.length

theorem gateCount : (program f q).length=size f q := by
  rw [program,Mux.sizeOfCircuit,List.length_map,stateCount];rfl

theorem dimensions :
    size f q+4=2+44*(8*n+5)+92*(8*n+5)*q.length+6*(32*4^rank f) := by
  rw [size,Mux.formula,wide]

theorem printed :
    rows (bits f q) (program f q) (output f q)=letters (Binary.Bottom.tape f (slots f) q) := by
  have a := Mux.prints (states n) (all n) (Balanced.select (fun _=>false))
    (Low.sheet f) (slots f) (q.map Low.stage) (fitsSlots f) (by
      intro g e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
      rw [Low.arity];decide)
  rw [depth,List.length_map,stateCount] at a
  exact a

def binary := encode (bits f q) (program f q) (output f q)
def count := records (bits f q) (size f q)

theorem compact :
    (binary f q).length≤287580*cost (bits f q) (size f q)+19360 := by
  rw [binary,←gateCount]
  exact codeSize _ _ _

theorem correct :
    run (Sheet.machine.explicit.row (binary f q)) (Sheet.tick (count f q))
      (Sheet.site (count f q))=play f.eval q (fun _=>false) := by
  rw [binary,count,←gateCount]
  exact quantified f q (slots f) _ _ _ (printed f q)

end Rule30.Succinct.Complex.Nor.QBF
