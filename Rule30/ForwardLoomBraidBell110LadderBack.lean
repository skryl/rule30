import Rule30.ForwardLoomBraidBell110LadderWall

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass (bit)

def reach (j : Nat) : Nat :=
  (0x6070001000102030405060708090001000102030405060708090a0b0c0d0e0f10111213141516000102030405000102030405000102030405060708090a0b0c0d0e0f10111213000100010200010203040506000102030400010200010001000102030405 >>> (8*j)) % 256

set_option maxHeartbeats 3000000 in
theorem checked : ∀k : Fin 101,
    let j : Int := ↑k.val+↑(reach k.val)
    reach k.val≤22 ∧ bit j=false ∧ bit (j+1)=true ∧ bit (j+2)=false := by decide +kernel

theorem sync (z i : Int) (t : Nat) :
    ∃j,i≤j ∧ j≤i+22 ∧ stock t (j+z)=false ∧ stock t (j+1+z)=true ∧ stock t (j+2+z)=false := by
  let k : Fin 101 := ⟨((95+(i+z)+11*↑t)%101).toNat,by omega⟩
  have e : (k.val:Int)=(95+(i+z)+11*↑t)%101 := by dsimp [k];omega
  obtain ⟨l,a,b,c⟩ := checked k
  refine ⟨i+↑(reach k.val),by omega,by omega,?_,?_,?_⟩
  · exact (bit.same (by omega)).trans a
  · exact (bit.same (by omega)).trans b
  exact (bit.same (by omega)).trans c

theorem force (a b c d e : Bool) :
    localRule a b c=false → localRule b c d=true → localRule c d e=false → a=true := by
  decide +revert

theorem resolve (x : Row) (t : Nat) (j : Int)
    (a : Ruler.frame x (t+1) j=false)
    (b : Ruler.frame x (t+1) (j+1)=true)
    (c : Ruler.frame x (t+1) (j+2)=false) :
    Ruler.frame x t j=true := by
  rw [HiddenTile.advance] at a b c
  rw [show j+1+1=j+2 by omega,show j+1+2=j+3 by omega] at b
  rw [show j+2+1=j+3 by omega] at c
  exact force _ _ _ _ _ a b c

theorem leftward (x y : Row) (t : Nat) (j : Int)
    (g : ∀i,i≤j → Ruler.frame x (t+1) i=Ruler.frame y (t+1) i)
    (p : Ruler.frame x t j=true) (q : Ruler.frame y t j=true)
    (i : Int) (l : i≤j) : Ruler.frame x t i=Ruler.frame y t i := by
  have h (m : Nat) : Ruler.frame x t (j-↑m)=Ruler.frame y t (j-↑m) ∧
      Ruler.frame x t (j-↑m-1)=Ruler.frame y t (j-↑m-1) := by
    induction m with
    | zero =>
      have k := g (j-1) (by omega)
      simp only [HiddenTile.advance,localRule,show j-1+1=j by omega,p,q,Bool.true_or] at k
      exact ⟨by simpa using p.trans q.symm,(by simpa using k)⟩
    | succ m ih =>
      have k := g (j-↑(m+1)-1) (by omega)
      rw [HiddenTile.advance,HiddenTile.advance,show j-↑(m+1)-1+1=j-↑m-1 by omega,
        show j-↑(m+1)-1+2=j-↑m by omega,ih.1,ih.2] at k
      refine ⟨by rw [show j-↑(m+1)=j-↑m-1 by omega,ih.2],?_⟩
      exact (by decide : ∀a b c d,localRule a b c=localRule d b c → a=d) _ _ _ _ k
  simpa only [show j-↑(j-i).toNat=i by omega] using (h (j-i).toNat).1

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
