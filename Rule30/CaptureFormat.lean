import Rule30.CaptureScan

/-!
Finite encodings for stationary capture. The installed receiver has
the stationary latch period on the left. It retains the given source
period on the right, independently of the reading time and pattern.
-/
namespace Rule30.Capture

structure Job where
  data : Row
  h : Nat
  a : Bool
  width : Nat

namespace Job

def base (x : Job) := axis x.h x.a-↑(margin x.h x.a)
def row (x : Job) := install x.data x.h x.a
def size (x : Job) := margin x.h x.a+x.width
def word (x : Job) := List.ofFn fun j : Fin x.size => x.row (x.base+j.val)

def encoding (r : Period) (plan : List Bool → Job) : Encoding where
  left := Latched.encode.left
  right := r
  start w := (plan w).base
  data w := (plan w).word

theorem encoded (r : Period) (plan : List Bool → Job) (w : List Bool)
    (tail : ∀ i : Nat, (plan w).data ((plan w).width+i : Nat)=r.read i) :
    (encoding r plan).row w=(plan w).row := by
  funext i
  let x := plan w
  simp only [Encoding.row,encoding]
  split
  · rename_i lt
    have a := left_tail x.data x.h x.a (x.base-i-1).toNat
    have eq : axis x.h x.a-↑(margin x.h x.a)-1-↑(x.base-i-1).toNat=i := by
      change i<x.base at lt
      unfold base at *
      omega
    rw [eq] at a
    exact a.symm
  rename_i hi
  change ¬i<x.base at hi
  simp only [word,List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (plan w).base+↑(i-(plan w).base).toNat=i by change x.base+↑(i-x.base).toNat=i;omega]
  rename_i lt
  let d := (i-x.base).toNat-x.size
  have a := right_tail x.data x.h x.a (x.width+d)
  have eq : axis x.h x.a+↑(x.width+d:Nat)=i := by
    change ¬(i-x.base).toNat<x.size at lt
    unfold d base size at *
    omega
  rw [eq] at a
  exact ((tail d).symm.trans a.symm)

end Job

namespace Scan
open Ruler Ruler.Tapped.Flow

def periodB : Period :=
  ⟨List.ofFn (fun i : Fin 20 => background i.val),by rw [List.length_ofFn];decide⟩

theorem pad (i : Nat) : periodB.read i=background (20+↑i) := by
  simp only [periodB,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [background,background,show ((↑(i%20):Int)%20).toNat=((20+(i:Int))%20).toNat by omega]

def Query.job (z : Query) : Job :=
  ⟨z.stream,z.horizon,true,(20-boundary z.width).toNat⟩

theorem Query.outside (z : Query) (i : Nat) :
    z.job.data (z.job.width+i : Nat)=periodB.read i := by
  rw [job]
  dsimp only
  rw [Query.stream,inputRow,shift,round,phase_step,pad]
  have neg : boundary z.width<0 := Int.lt_of_lt_of_le (unbounded _) (by omega)
  rw [show boundary z.width+↑((20-boundary z.width).toNat+i:Nat)=20+↑i by omega]
  exact Ruler.finite _ _ (by omega)

def encoding (plan : List Bool → Query) := Job.encoding periodB (fun w => (plan w).job)

theorem encoded (plan : List Bool → Query) (w : List Bool) :
    (encoding plan).row w=(plan w).row :=
  Job.encoded _ _ _ (plan w).outside

theorem encoded_capture (plan : List Bool → Query) (w : List Bool)
    (small : (plan w).count≤4) (t : Nat) :
    let q := plan w
    TritLatch.pulse.fires (run ((encoding plan).row w) t) ↔
      q.reports≤t ∧ (t-q.reports)%17=0 ∧
        ∃ m<q.count, q.read m 0=q.a ∧ q.read m 1=q.b := by
  rw [encoded];exact (plan w).capture small t

end Scan
end Rule30.Capture
