import Rule30.PentaTollEyeRun

/-! Finite encodings for periodic western programs. The
trajectory used to certify periodicity can take fresh eastern
bits. The installation does not need to predict those bits. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined encode)
set_option Elab.async false
variable {p : Program} {v : Values} {n r : Nat}

def Repeats (p : Program) (n r : Nat) := 0<r ∧ ∀i,n≤i → p (i+r)=p i
def code (p : Program) (n r : Nat) (a : Five.State) (f : List Bool → Five.State) :=
  encode (row p a) (69537*(n+r)) (139074*(n+r)) 8 (fun w => row p (f w))

theorem Repeats.same (h : Repeats p n r) : supply p (n+r)=supply p n := by
  have e (k i : Nat) (l : n≤i) : build p (i+r) k=build p i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.2 i l,show i+r+1=i+1+r by omega,ih _ (by omega)]
  funext j
  rw [supply,supply,e _ _ (by omega)]

theorem Repeats.returned (h : Repeats p n r) (g : Law (row p (data p v 0)) p v)
    (j : Int) (l : j≤ -1-↑(69537*(n+r):Nat)) :
    right (row p (data p v 0)) (69537*(n+r)) j=
      right (row p (data p v 0)) (69537*n) (j+↑(69537*r:Nat)) := by
  let i := j+69537*(↑(n+r:Nat):Int)
  have a := ((seed p (data p v 0)).advance g (n+r)).1.base i (by unfold i;omega)
  have b := ((seed p (data p v 0)).advance g n).1.base i (by unfold i;omega)
  rw [h.same] at a
  rw [right,right,show j+↑(69537*(n+r):Nat)=i by unfold i;omega,
    show j+↑(69537*r:Nat)+↑(69537*n:Nat)=i by unfold i;omega]
  exact a.trans b.symm

theorem Repeats.determined (h : Repeats p n r) (g : Law (row p (data p v 0)) p v) :
    Determined (row p (data p v 0)) (-1-↑(69537*(n+r):Nat)) (139074*(n+r)) := by
  have q := h.1
  rw [show 139074*(n+r)=2*(69537*(n+r)) by omega]
  exact determines (d:=69537*r) (s:=69537*n) (by omega) (by omega) (h.returned g)

theorem Repeats.built (h : Repeats p n r) (g : Law (row p (data p v 0)) p v)
    (f : List Bool → Five.State) (w : List Bool) :
    (code p n r (data p v 0) f).row w=row p (f w) := by
  apply (h.determined g).encoded (m:=8) (f:=fun u => row p (f u))
  · intro j l
    rw [row,row,if_pos l,if_pos l]
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega)]

theorem budget (p : Program) (n r : Nat) (a : Five.State) (f : List Bool → Five.State) (w : List Bool) :
    let b := code p n r a f
    (b.data w).length+b.left.bits.length≤69537*(n+r)+8+2^(139074*(n+r)) :=
  Diagonal.Packets.Spatial.budget _ _ _ _ _ _

end Rule30.Penta.Toll.Eye
