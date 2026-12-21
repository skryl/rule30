import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffChannel

/-!
A passive 48-ray spacer retains the live count and adds
three periods to the common preparation time. The spacing
will let both terminal operands start as plain literal cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

def plates : Nat → List Tile
  | 0 => []
  | j+1 => 0::2::plates j

private def pad : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨3,[(14,digits "22120121220122120121220012120")],digits "212012"⟩]

theorem spare : Trio.Panel (pattern 2) (pattern 2) (tape [0,2]) 48 3 :=
  verify (ts:=[0,2]) (gs:=pad) (by decide +kernel)

theorem plateSize (j : Nat) : span (plates j)=48*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show plates (j+1)=[0,2]++plates j by rfl,span_append,ih,
      show span [0,2]=48 by rfl]
    omega

theorem tune (hn : 2≤n) (h : Weight.State x n (j+i) 2) (d : drop x n=tape (plates m) s) :
    Weight.State x (n+48*m) (j+3*m+i) 2 ∧ drop x (n+48*m)=s := by
  induction m generalizing n j with
  | zero => exact ⟨h,d⟩
  | succ m ih =>
    rw [show plates (m+1)=[0,2]++plates m by rfl,tape_append] at d
    have z := Weight.cross spare hn h d
    rw [show j+i+3=j+3+i by omega] at z
    rw [show n+48*(m+1)=n+48+48*m by omega,show j+3*(m+1)=j+3+3*m by omega]
    exact ih (by omega) ⟨z.1,z.2⟩ (spare.after d)

theorem padded {c : Terminal} (v : c.Works k) (hn : 2≤n)
    (h : Weight.State x n (j+i) 2)
    (d : drop x n=tape (plates m) (c.stock (j+3*m) k)) :
    Window (steps x (c.delay (j+3*m) k)) (n+(48*m+18886)) c.width (c.atScore k i).testBit := by
  obtain ⟨a,b⟩ := tune hn h d
  rw [←Nat.add_assoc]
  exact v.drive (by omega) a b

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
