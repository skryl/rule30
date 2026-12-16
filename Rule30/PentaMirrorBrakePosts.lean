import Rule30.PentaMirrorBrakeDial

/-! Two evenly spaced sequences of fixed stops. A panel needs no
distance, time or ordinal input once installed. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


def jump (D : Nat) := span D-69537
def pace (D : Nat) := span D+69537

def rank (D N i : Nat) : Nat :=
  let j := 2*((i-place D N 0)/jump D)
  if i=place D N j then j else j+1

def field (D N i : Nat) :=
  let k := rank D N i
  if i=0 then stop .wait i 0 8
  else if i=place D N k then stop (flash k) i (date D N k) (length k)
  else Panel.free

def color (D N : Nat) (z : Row) (i : Nat) := gate (field D N i) (read z i)

variable {D N : Nat} (g : Good D N)
include g

theorem farther (k : Nat) : place D N k<place D N (k+1) := by
  obtain ⟨a,b,e⟩ := speed g k
  have := large g
  unfold length at e
  omega

theorem two (k : Nat) :
    place D N (k+2)=place D N k+jump D ∧ date D N (k+2)=date D N k+pace D := by
  obtain ⟨a,b,e⟩ := speed g k
  obtain ⟨v,w,y⟩ := speed g (k+1)
  rw [show k+1+1=k+2 by omega] at v w y
  have := large g
  unfold length at e y b w
  unfold jump pace
  omega

omit g in
theorem gridAux (f : Nat → Nat) (d : Nat) (e : ∀k,f (k+2)=f k+d) (k n : Nat) :
    f (k+2*n)=f k+d*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ 2,←Nat.add_assoc,e,ih,Nat.mul_succ d,Nat.add_assoc]

theorem grid (k n : Nat) :
    place D N (k+2*n)=place D N k+jump D*n ∧ date D N (k+2*n)=date D N k+pace D*n :=
  ⟨gridAux (place D N) _ (fun j => (two g j).1) k n,
   gridAux (date D N) _ (fun j => (two g j).2) k n⟩

theorem counts (i n : Nat) (h : place D N 0≤i) :
    rank D N (i+jump D*n)=rank D N i+2*n := by
  have p : 0<jump D := by have := large g;unfold jump;omega
  rw [rank,rank,show i+jump D*n-place D N 0=jump D*n+(i-place D N 0) by omega,
    Nat.mul_add_div p,Nat.add_comm n,Nat.mul_add,(grid g _ n).1]
  split <;> split <;> omega

theorem number (k : Nat) : rank D N (place D N k)=k := by
  have a : rank D N (place D N 0)=0 := by simp [rank]
  have b : rank D N (place D N 1)=1 := by
    have m : place D N 0<place D N 1 := farther g 0
    have r := farther g 1
    rw [show 1+1=0+2 by rfl,(two g 0).1] at r
    simp [rank,Nat.div_eq_of_lt (show place D N 1-place D N 0<jump D by omega),
      Nat.ne_of_gt m]
  rcases (show k=0+2*(k/2) ∨ k=1+2*(k/2) by omega) with e|e
  · rw [e,(grid g _ _).1,counts g _ _ (Nat.le_refl _),a]
  rw [e,(grid g _ _).1,counts g _ _ (Nat.le_of_lt (farther g 0)),b]

theorem panel (k : Nat) :
    field D N (place D N k)=stop (flash k) (place D N k) (date D N k) (length k) := by
  have l := (coords g k).2.2
  simp [field,number g,Nat.ne_of_gt l]

theorem same (i : Nat) (l : place D N 0≤i) :
    field D N (i+jump D*78474)=field D N i := by
  let k := rank D N i
  have m := (coords g 0).2.2
  have e := grid g k 78474
  have a : flash (k+2*78474)=flash k := by unfold flash;rw [show (k+2*78474)%2=k%2 by omega]
  have b : length (k+2*78474)=length k := by unfold length;omega
  simp only [field,counts g i _ l,←show k=rank D N i from rfl,e.1,e.2,a,b,
    if_neg (by omega : i+jump D*78474≠0),if_neg (by omega : i≠0),Nat.add_right_cancel_iff]
  split
  · rw [stop,stop,sameFace (i:=i+jump D*78474) (j:=i) (t:=date D N k+pace D*78474)
        (u:=date D N k) (by omega) (by omega),
      sameFace (i:=i+jump D*78474) (j:=i) (t:=date D N k+pace D*78474+length k)
        (u:=date D N k+length k) (by omega) (by omega)]
  rfl

end Rule30.Penta.Mirror.Brake
