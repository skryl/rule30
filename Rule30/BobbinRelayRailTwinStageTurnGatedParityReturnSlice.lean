import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnRear

/-!
Read the ancestral word from the first broken checkerboard pair to ray zero.
The ten-bit test succeeds there and fails four sites east on the next tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open WriteChain.Strip (atBit Final normal)
abbrev Text := WriteChain.Strip.Word

def block (x : Tape) : Nat → Text
  | 0 => []
  | m+1 => x m::block x m

theorem length (x : Tape) (m : Nat) : (block x m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [block,List.length_cons,ih]

theorem bit (x : Tape) (m j : Nat) (l : j<m) :
    atBit (block x m) j=x (m-1-j) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [block,atBit,ih _ (by omega),show m-1-j=m+1-1-(j+1) by omega]

theorem last {x : Tape} (h : x 0=true) (m : Nat) (b : Bool) :
    Final b (block x (m+1)) := by
  induction m generalizing b with
  | zero => exact h
  | succ m ih => rw [block,Final];exact ih _

def pastBit (e : Entry) (u : Nat) := e.bits.testBit (e.ray-u)
def laterBit (e : Entry) (u : Nat) :=
  localRule (pastBit e (u+3)) (pastBit e (u+4)) (pastBit e (u+5))

def prefixValue (f : Nat → Bool) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (f j).toNat + 2*prefixValue f (j+1) n

theorem found (b c p : Bool) :
    let e := entry b c p
    pastBit e 0=true ∧
    Coupler.Stripe.Form (prefixValue (pastBit e) 0 10) ∧
    ¬Coupler.Stripe.Form (prefixValue (laterBit e) 0 10) := by
  simp only [Coupler.Stripe.Form]
  cases b <;> cases c <;> cases p <;> decide +kernel

variable {x : Tape} {e : Entry} {n : Nat}

theorem head (d : drop x n=tape e) (j : Nat) (h : j≤e.ray) :
    atBit (block x (n+e.ray+1)) j=pastBit e j := by
  rw [bit _ _ _ (by omega),show n+e.ray+1-1-j=n+(e.ray-j) by omega]
  change drop x n (e.ray-j)=_
  rw [d,tape,if_pos (by omega)]
  rfl

theorem origin (d : drop x n=tape e) :
    RingScan.row x=(fun z => WriteChain.Strip.seed (block x (n+e.ray+1)) (z+↑(n+e.ray+1 : Nat))) := by
  funext z
  simp only [RingScan.row,WriteChain.Strip.seed]
  by_cases g : z>0
  · rw [if_pos g,if_neg (by omega),WriteChain.Strip.empty_above _ (by rw [length];omega)]
  rw [if_neg g]
  split
  · rename_i q
    let j := (-z).toNat-n
    rw [show (-z).toNat=n+j by unfold j;omega]
    change drop x n j=_
    rw [d,tape,if_neg (by unfold j;omega),stripe,WriteChain.Strip.stripe]
    unfold j odd
    rcases (show (e.ray+1)%2=0 ∨ (e.ray+1)%2=1 by omega) with r|r <;>
      rw [r] <;> simp <;> omega
  rw [bit _ _ _ (by omega)]
  congr 1
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
