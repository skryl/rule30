import Rule30.Quad.RisingStages

/-!
The positions, intervention time, detector comparison and the
revisit at the next stage are stated in the original coordinates.
-/
namespace Rule30.Quad.Rising
open Compact (alarm)
open Parity (seed date)
open Parity.Choice.Link (Chain)
open Fresh (assign)

def place (r n : Nat) : Int := ↑(offset r n)+8
def sample (r n i : Nat) := offset r (n+1)+date i
def start (r n i k d : Nat) := offset r n+date i-(k+d)
def waitTime (r n k : Nat) := offset r (n+1)-offset r n+k

def Path (a r n i k d : Nat) :=
  let x := seed a
  let t := start r n i k d
  let u := run x t
  let v := assign u (place r n) (!u (place r n))
  let w := run v (waitTime r n k)
  let s := sample r n i
  let y := run x s
  let z := run w d
  let E := offset r (n+1)
  let b := run x (date i) 1
  (i=2*n+1 ∨ i=2*n+2) ∧ 1≤k ∧ k≤2 ∧ (d=7 ∨ d=11) ∧
  t+waitTime r n k+d=s ∧
  u (place r n)=run x (date i-(k+d)) 8 ∧
  (∀ j, v j≠u j ↔ j=place r n) ∧
  run x (s-d) (place r (n+1))=false ∧ w (place r (n+1))=true ∧
  y (↑E+1)=b ∧ z (↑E+1)=(!b) ∧
  (alarm.fires (shift y E) ↔ b=true) ∧
  (alarm.fires (shift z E) ↔ b=false) ∧
  (alarm.fires (shift (run (assign w (place r (n+1)) false) d) E) ↔ b=true)

variable {a r n i k d : Nat}

private theorem answer {b : Bool} (h : Chain (run (seed a) (date i-(k+d))) k d b)
    (len : k+d≤date i) : run (seed a) (date i) 1=b := by
  have z := h.original.result
  rw [←run_add,←run_add,Nat.sub_add_cancel len] at z
  exact z

theorem route (h : Loaded a r) (n : Nat) : ∃ i k d, Path a r n i k d := by
  obtain ⟨i,k,d,b,idx,pos,sm,len,chain,info⟩ := stage h n
  have le : k+d≤date i := by unfold date;omega
  have size := increasing r n
  have addr : target (depth r n) factor=offset r (n+1) := (extend _ _).symm
  have gap : delay (depth r n)*factor=offset r (n+1)-offset r n := by
    rw [extend,target,offset]
    omega
  have clock : date i-(k+d)+offset r n=start r n i k d := by unfold start;omega
  have read : date i-(k+d)+(offset r (n+1)+k+d)=sample r n i := by unfold sample;omega
  have beforeRead : date i-(k+d)+(offset r (n+1)+k)=sample r n i-d := by
    unfold sample;omega
  unfold IsTest at info
  dsimp only at info
  rw [addr,gap,show delay (depth r n)=offset r n by rfl,←run_add,clock] at info
  rw [←run_add (seed a) (date i-(k+d)) (offset r (n+1)+k+d),read,
    ←run_add (seed a) (date i-(k+d)) (offset r (n+1)+k),beforeRead] at info
  refine ⟨i,k,d,?_⟩
  unfold Path
  dsimp only
  rw [answer chain le]
  exact ⟨idx,pos,sm,len,by unfold start waitTime sample;omega,info⟩

end Rule30.Quad.Rising

namespace Rule30.Quad.Rising

theorem outside (r n : Nat) : (r:Int)+↑n<place r n ∧ place r n<place r (n+1) := by
  have u := ahead r n
  have v := increasing r n
  unfold place
  omega

theorem indefinitely {a r : Nat} (h : Loaded a r) :
    ∃ I K D : Nat → Nat, ∀ n : Nat,
      Path a r n (I n) (K n) (D n) ∧
      (r:Int)+↑n<place r n ∧ place r n<place r (n+1) ∧
      let u := sample r n (I n)
      let v := start r (n+1) (I (n+1)) (K (n+1)) (D (n+1))
      u+259≤v ∧ v≤u+808 := by
  let I := fun n => Classical.choose (route h n)
  have q := fun n => Classical.choose_spec (route h n)
  let K := fun n => Classical.choose (q n)
  have z := fun n => Classical.choose_spec (q n)
  let D := fun n => Classical.choose (z n)
  have p (n : Nat) : Path a r n (I n) (K n) (D n) := Classical.choose_spec (z n)
  refine ⟨I,K,D,fun n => ⟨p n,(outside r n).1,(outside r n).2,?_⟩⟩
  have hi := (p n).1
  have hj := (p (n+1)).1
  have lo := (p (n+1)).2.1
  have up := (p (n+1)).2.2.1
  have len := (p (n+1)).2.2.2.1
  dsimp only [sample,start,Parity.date]
  omega

end Rule30.Quad.Rising
