import Rule30.PentaTollSwiftBootRun

/-! Finite installation for a menu with a finite prefix and
periodic continuation. The left spatial period produced here
can depend on the prefix. The right background is all zero. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined)
set_option Elab.async false

variable {p : Program} {s u : Menu} {n m d : Nat}

theorem sameSupply (phase : n%3=m%3) (cards : ∀i,p (n+i)=p (m+i))
    (values : ∀i,s ((n+i)/3)=u ((m+i)/3)) :
    supply p s n=supply p u m := by
  have a (i : Nat) : openGroup s (n+i)=openGroup u (m+i) := by
    rw [openGroup,openGroup,values,fresh,fresh,show (n+i)%3=(m+i)%3 by omega]
  have t (i : Nat) : dest p s (n+i)=dest p u (m+i) := by
    funext q
    simp only [dest,take,face,Nat.add_assoc,cards,a,values]
  have h (i : Nat) (x : Row) : load p s (n+i) x=load p u (m+i) x := by
    simp only [load,mid,last,t,lead,take,Nat.add_assoc,cards,a]
  have b (i k : Nat) : build p s (n+i) k=build p u (m+i) k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h,Nat.add_assoc,Nat.add_assoc,ih]
  funext j
  rw [supply,supply]
  have g := b 0 ((-j).toNat/139074+1)
  rw [Nat.add_zero n,Nat.add_zero m] at g
  rw [g]

def Fixed (p : Program) (s : Menu) (n d : Nat) :=
  0<d ∧ supply p s (n+d)=supply p s n

def code (p : Program) (s : Menu) (n d : Nat) :=
  Diagonal.Packets.Spatial.encode (row p s) (length*(n+d)) (2*(length*(n+d))) 8 (fun _ => row p s)

theorem Fixed.determined (h : Fixed p s n d) :
    Determined (row p s) (-1-↑(length*(n+d):Nat)) (2*(length*(n+d))) := by
  have q := Nat.mul_pos (show 0<length by decide) h.1
  apply determines (s:=length*n) (d:=length*d) q (by rw [Nat.mul_add];omega)
  intro i l
  have a := ((seed p s).live (n+d)).base (i+↑(length*(n+d):Nat)) (by omega)
  have b := ((seed p s).live n).base (i+↑(length*(n+d):Nat)) (by omega)
  rw [h.2] at a
  rw [right,right,show i+↑(length*d:Nat)+↑(length*n:Nat)=i+↑(length*(n+d):Nat) by
    rw [Nat.mul_add];omega]
  exact a.trans b.symm

theorem Fixed.built (h : Fixed p s n d) : (code p s n d).row []=row p s := by
  apply h.determined.encoded (m:=8) (f:=fun _ => row p s)
  · exact fun _ _ => rfl
  intro i l
  rw [row,if_neg (by omega),if_neg (by omega)]

theorem Fixed.ready (h : Fixed p s n d) : Fits ((code p s n d).row []) p s := by
  rw [h.built]
  exact seed _ _

theorem budget (p : Program) (s : Menu) (n d : Nat) :
    let b := code p s n d
    (b.data []).length+b.left.bits.length≤length*(n+d)+8+2^(2*(length*(n+d))) :=
  Diagonal.Packets.Spatial.budget _ _ _ _ _ _

end Rule30.Penta.Toll.Swift.Hold.Boot
