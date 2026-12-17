import Rule30.BobbinLogicMemoryTransfer

/-! No timer at the front. The whole driver is n copies of 34.
The hidden copy at the end accounts for the count n+1. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word)
open Pendulum (iterate delta Steady Slip Locked)
open Action (act below rep)
set_option Elab.async false

def driver (n : Nat) := rep marker n

theorem peel (r : Tape) (t : Nat) :
    iterate 0 (marker++r) t=marker++iterate 1 r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate,iterate,ih,Branch.sec,send.append,
      show send 0 marker=⟨1,marker⟩ by decide]
    rfl

theorem discharge (r : Tape) (t : Nat) :
    delta 0 (marker++r) t=(send 1 (iterate 1 r t)).write := by
  have h := Affine.endAt 0 (iterate 0 (marker++r) t)
  rw [(show ∀d : Digit,0+d=d by decide)] at h
  rw [delta,Branch.jump,←h,peel,send.append,show send 0 marker=⟨1,marker⟩ by decide];rfl

theorem prefixes (n t : Nat) (g : Steady 0 (driver (n+1)) t) :
    act (driver n) (List.replicate t 1)=List.replicate t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have z : delta 0 (marker++driver n) t=0 := g _ (Nat.lt_succ_self _)
    rw [discharge] at z
    rw [List.replicate_succ',List.replicate_succ' (n:=t) (a:=(0:Digit)),Action.extend,
      ih (g.earlier (Nat.le_succ _)),Pendulum.margin,act,z,act]

theorem arm (n t : Nat) (d : Digit) (g : Steady 0 (driver (n+1)) t)
    (a : delta 0 (driver (n+1)) t=d) :
    ∃v,Armed (driver n) t d v := by
  change delta 0 (marker++driver n) t=d at a
  rw [discharge] at a
  refine ⟨_,?_,rfl⟩
  rw [List.replicate_succ',Action.extend,prefixes _ _ g,Pendulum.margin,act,a,act]

def Decision (k t : Nat) := ∃d,Slip 0 (driver (5^k)) t d
def Stable (k : Nat) := Locked 0 (driver (5^k))

theorem coefficient (d : Digit) (h : d≠0) :
    ∃m : Nat,1≤m ∧ m≤4 ∧ phase m*d=2 := by
  have q : d=1 ∨ d=2 ∨ d=3 ∨ d=4 :=
    (show ∀i : Digit,i≠0 → i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) _ h
  rcases q with rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,by decide,rfl⟩
  · exact ⟨1,by decide,by decide,rfl⟩
  · exact ⟨4,by decide,by decide,rfl⟩
  exact ⟨3,by decide,by decide,rfl⟩

variable {n t k u j : Nat}

theorem Decision.ready (h : Decision k t) :
    ∃m,1≤m ∧ m≤4 ∧ ∀n,n+1=5^k*m → ∃v,Armed (driver n) t 2 v := by
  obtain ⟨d,b,c,a⟩ := h
  obtain ⟨m,p,z,e⟩ := coefficient d a
  refine ⟨m,p,z,?_⟩
  intro n l
  apply arm
  · rw [l,driver,Action.rep.mul]
    exact b.multiple _
  unfold driver at b c
  rw [l,driver,Action.rep.mul,b.scale,c,e]

theorem Decision.program (h : Decision k t) :
    ∃m,1≤m ∧ m≤4 ∧ ∃a,∀n,a≤n → Switch (driver (5^k*m-1)) t n := by
  obtain ⟨m,p,l,g⟩ := h.ready
  have c := Nat.mul_pos (Nat.pow_pos (show 0<5 by decide) (n:=k)) p
  obtain ⟨v,d⟩ := g _ (Nat.sub_add_cancel c)
  exact ⟨m,p,l,switch d⟩

theorem Decision.order (h : Decision k t) (g : Decision j u) (l : k<j) : t<u := by
  obtain ⟨d,a,_,_⟩ := h
  obtain ⟨e,_,b,c⟩ := g
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j from l)
  have s : Steady 0 (driver (5^(k+1+v))) (t+1) := by
    rw [driver,Nat.pow_add,Nat.pow_succ,Action.rep.mul,Action.rep.mul]
    exact a.five.multiple _
  exact Nat.gt_of_not_le (fun z => c (b.symm.trans (s _ (by omega))))

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
