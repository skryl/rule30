import Rule30.PentaMirrorRollZone

/-! A fixed grouping of the ordinary marker orbit. A stop contains
exactly the 27 cells of the trigger window. Between stops, groups
of at most three cells supply the extra travel time. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


open Brake (jump)

def extra (k r : Nat) := if r=0 then 0 else min (2*r+24) (length k)
def inner (D N i k : Nat) :=
  i+early k+extra k (i-place D N k)
def base (D N i : Nat) :=
  if i=0 then 0 else if i<place D N 0 then i+8 else inner D N i (zone D N i)
def size (D N i : Nat) := base D N (i+1)-base D N i
def panel (D N i : Nat) :=
  let k := zone D N i
  if i=place D N k then flash k else Color.go

variable {D N i k : Nat} (g : Good D N)
include g

theorem entry (h : covers D N i k) : base D N i=inner D N i k := by
  have l := Nat.le_trans (order g (Nat.zero_le k)) h.1
  have := (coords g 0).2.2
  rw [base,if_neg (by omega),if_neg (by omega),one g h]

theorem start (k : Nat) : base D N (place D N k)=date D N k := by
  rw [entry g ⟨Nat.le_refl _,Brake.farther g k⟩,inner,Nat.sub_self,extra,
    if_pos rfl,Nat.add_zero]
  exact (coords g k).2.1.symm

theorem window (k : Nat) : size D N (place D N k)=27 := by
  have a := (stretch g k).1
  have e := (coords g k).2.1
  rw [size,start g,entry g (k:=k) ⟨by omega,by omega⟩,inner,Nat.add_sub_cancel_left]
  have v : extra k 1=26 := by
    rw [extra,if_neg (by decide),Nat.min_eq_left]
    unfold length;omega
  rw [v];omega

theorem before (l : i<place D N 0) : base D N (i+1)=i+1+8 := by
  by_cases e : i+1=place D N 0
  · rw [e,start g,(coords g 0).2.1]
    rfl
  rw [base,if_neg (Nat.succ_ne_zero _),if_pos (by omega)]

theorem after (e : covers D N i k) : base D N (i+1)=inner D N (i+1) k := by
  have a := e.1
  have b := e.2
  by_cases h : i+1=place D N (k+1)
  · have y := (stretch g k).2
    have v : extra k (place D N (k+1)-place D N k)=length k := by
      rw [extra,if_neg (by omega),Nat.min_eq_right y]
    rw [h,start g,(coords g (k+1)).2.1,inner,v,advance,Nat.add_assoc]
  exact entry g ⟨by omega,by omega⟩

theorem widths (i : Nat) : 1≤size D N i ∧ size D N i≤27 := by
  by_cases b : i<place D N 0
  · rw [size,before g b,base,if_pos b]
    split <;> omega
  have e := assigned g (Nat.le_of_not_gt b)
  by_cases s : i=place D N (zone D N i)
  · rw [s,window g];decide
  have a := e.1
  rw [size,after g e,entry g e,inner,inner,extra,extra,
    if_neg (by omega),if_neg (by omega)]
  omega

theorem expand (i : Nat) (l : place D N 0≤i) :
    base D N (i+jump D)=base D N i+Brake.pace D := by
  let k := zone D N i
  have a : early (k+2)=early k+2*69537 := by unfold early send;omega
  have b : ∀r,extra (k+2) r=extra k r := by
    intro r
    unfold extra
    rw [show length (k+2)=length k by unfold length;omega]
  have z := large g
  rw [entry g (assigned g (show place D N 0≤i+jump D by omega)),entry g (assigned g l),
    nextZone g l,inner,inner,a,(Brake.two g _).1,Nat.add_sub_add_right,b]
  unfold k Brake.jump Brake.pace
  omega

theorem repeatField (i : Nat) (l : place D N 0≤i) :
    size D N (i+jump D)=size D N i ∧ panel D N (i+jump D)=panel D N i := by
  constructor
  · rw [size,size,show i+jump D+1=i+1+jump D by omega,
      expand g (i+1) (by omega),expand g i l,Nat.add_sub_add_right]
  rw [panel,panel,nextZone g l]
  rw [(Brake.two g _).1]
  simp only [Nat.add_right_cancel_iff,flash,show (zone D N i+2)%2=zone D N i%2 by omega]

end Rule30.Penta.Mirror.Roll
