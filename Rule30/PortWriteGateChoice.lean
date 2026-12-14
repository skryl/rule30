import Rule30.PortWriteGateRun

/-!
The all-input interface returns whenever the next answer is zero.
A one-cell comparison at such a visit gives the opposite answer,
leaves the continuation intact and admits the same logic thereafter.
-/
namespace Rule30.PortWrite.Gate
open Carrier
open Plan.Packed (pack pack_bit pack_lt)

def Armed (v : Bits) := pack v 9=319

variable {v : Bits}

private theorem exact_word (x : Fin 512) (h : readyWord x.val=true) :
    operation (x.val.testBit 0) (x.val.testBit 6) (x.val.testBit 8)=false ↔
      x.val=319 := by
  decide +revert +kernel

theorem Ready.armed (h : Ready v) : next v 0=false ↔ Armed v := by
  let x := pack v 9
  have a := exact_word ⟨x,pack_lt _ _⟩ h
  have s : Packed.Fits v x 9 := Packed.packed _ _
  rw [h.command.2,s 0 (by decide),s 6 (by decide),s 8 (by decide)]
  exact a

theorem Armed.interface (h : Armed v) : v=input true false true (suffix v 9) := by
  funext i
  rw [input]
  split
  · rename_i hi
    have e := Packed.packed v 9 i hi
    rw [show pack v 9=319 from h] at e
    exact e
  rw [suffix,Nat.add_sub_of_le (by omega)]

theorem common (r s t : Bool) (v : Bits) (i : Nat) (a : i≠0) (b : i≠6) (c : i≠8) :
    input r s t v i=input true false true v i := by
  rw [input,input]
  split
  · rename_i hi
    rcases show i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=7 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases r <;> cases s <;> cases t <;> decide
  rfl

theorem answered (r s t : Bool) (v : Bits) :
    next (input r s t v) 0=operation r s t := by
  obtain ⟨h,a,b,c,_⟩ := entry r s t v
  rw [h.command.2,a,b,c]

theorem launchRow (v : Bits) (k : Nat) : station v k=row (record v k) := by
  funext i
  rw [row,start,load]
  split
  · rename_i le
    exact (stage v k).1 _ le
  have e := congrFun (stage v k).2 (i-1).toNat
  rw [read,show (↑(i-1).toNat:Int)+1=i by omega] at e
  exact e

theorem startBit (v : Bits) :
    run (row v) 14 (-1)=next v 0 := by
  have a := at_site v 1 0
  rw [show record v 1=next v from advance v 0] at a
  exact a

def single (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i


def change (k : Fin 3) (v : Bits) : Bits :=
  input (k.val != 0) (k.val==1) (k.val != 2) (suffix v 9)

def place (k : Fin 3) : Int := if k.val=0 then 1 else if k.val=1 then 7 else 9

theorem Armed.changed (h : Armed v) (k : Fin 3) :
    single (row v) (place k)=row (change k v) := by
  funext i
  rw [single,row,row,start,start,load,load]
  by_cases a : i≤0
  · have lt : 0<place k := by unfold place;split <;> first | omega | split <;> omega
    rw [if_pos a,if_pos a,if_neg (by omega)]
  rw [if_neg a,if_neg a,change]
  let j := (i-1).toNat
  have e := congrFun h.interface j
  change (if i=place k then !v j else v j) = _
  -- Push the common prefix through each of the three literal positions.
  have b : i=1 ∨ i=7 ∨ i=9 ∨ (i≠1 ∧ i≠7 ∧ i≠9) := by omega
  rcases b with rfl | rfl | rfl | ⟨l,m,n⟩
  · simp only [e,place]
    rcases k with ⟨k,hk⟩
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl | rfl | rfl <;> simp [j,input] <;> decide
  · simp only [e,place]
    rcases k with ⟨k,hk⟩
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl | rfl | rfl <;> simp [j,input] <;> decide
  · simp only [e,place]
    rcases k with ⟨k,hk⟩
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl | rfl | rfl <;> simp [j,input] <;> decide
  have neq : i≠place k := by unfold place;split <;> first | assumption | split <;> assumption
  rw [if_neg neq,e,common (k.val != 0) (k.val==1) (k.val != 2) _ _ (by omega)
    (by omega) (by omega)]

theorem Ready.sensitive (h : Ready v) (k : Nat) (zero : record v (k+1) 0=false)
    (j : Fin 3) :
    run (single (station v k) (place j)) 14 (-1)=true ∧
    Ready (read (single (station v k) (place j))) := by
  rw [advance] at zero
  have e := (h.running k).armed.mp zero
  rw [launchRow,e.changed,startBit,change,answered]
  refine ⟨?_,?_⟩
  · decide +revert +kernel
  rw [row,start,loaded]
  exact (entry _ _ _ _).1

end Rule30.PortWrite.Gate
