import Rule30.ForwardLoomBraidBell110LinkWall
import Rule30.WatchHeadCanalRefrainContacts

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control.Motion.Vault (Ray.walk)

def delta (a : Bool) (j r : Nat) :=
  Ruler.frame (seed a) (2*2^j) (51-↑r) ^^ seed a (51-↑r)
def bound (j : Nat) := 22351+2*(2*2^j)
def address (a : Bool) (j : Nat) := Odometer.first (delta a j) (bound j)

theorem top (a : Bool) : Fast.Top (seed a) 13 (Refrain.bits a) := by
  intro i
  rw [seed,entry,if_neg (by omega),if_neg (by omega),east,bits,
    show ((13:Int)+↑i).toNat=13+i by omega,Nat.testBit_shiftLeft]
  simp [Refrain.bits,show 13+i-13=i by omega]

theorem fixed (a : Bool) : ∀i : Int,i≥51 → Ruler.frame (seed a) 2 i=seed a i :=
  (top a).returns (P:=2) (k:=38) (by cases a <;> decide +kernel)

theorem changed (a : Bool) (j : Nat) :
    Ruler.frame (seed a) (2*2^j) (51-↑(address a j)) ≠ seed a (51-↑(address a j)) := by
  intro q
  have e : delta a j (address a j)=false := by rw [delta,q,Bool.xor_self]
  obtain ⟨_,before,last⟩ := Odometer.first_spec (delta a j) (bound j)
  have d : address a j=bound j := last e
  have h (i : Int) (l : 51-↑(bound j)≤i) :
      Ruler.frame (seed a) (2*2^j) i=seed a i := by
    by_cases u : i>51
    · have v (n : Nat) : ∀z : Int,z≥51 → Ruler.frame (seed a) (2*n) z=seed a z := by
        induction n with
        | zero => rw [Nat.mul_zero,Ruler.origin];intro;intros;rfl
        | succ n ih =>
          intro z m
          rw [Nat.mul_succ,Ruler.add,Ruler.same ih _ _ m]
          exact fixed a z m
      exact v _ _ (by omega)
    let r := (51-i).toNat
    have g : delta a j r=false := by
      have b : r≤address a j := by unfold r;omega
      by_cases w : r=address a j
      · rw [w];exact e
      exact before r (show r<address a j by omega)
    rw [delta,show (51:Int)-↑r=i by unfold r;omega] at g
    exact (by decide : ∀a b : Bool,(a ^^ b)=false → a=b) _ _ g
  obtain ⟨i,l,_,ne⟩ := discrepancy a j
  apply ne
  rw [Nat.add_comm 21163 (2*2^j),Ruler.add,Ruler.same h _ _ (by unfold bound;omega)]

def sender (a : Bool) : Fast.Clock where
  x := seed a
  d := 51
  P := 2
  E := Binary.age 0 [a]
  B := address a
  H := fixed a
  L := changed a

theorem loadedClock (a : Bool) : Binary.Loaded (sender a) Refrain.program := by
  have g : (List.ofFn fun i : Fin (Fast.raw Refrain.program).length =>
      (Refrain.bits a).testBit (38+i.val))=Fast.raw Refrain.program := by
    cases a <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←top a]
  change seed a (51+↑i.val)=_
  congr 1;omega

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
