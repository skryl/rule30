import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineLoad

/-! A single high at site zero supplies the 64-tick period
for the eastern suffix. All adaptive input locations are
computed from that fixed reference and the literal list. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def one : Row := fun i => decide (i=0)
def root := base one

theorem oneHigh : Flow.Edge one 0 := by
  exact ⟨by decide,fun i l => decide_eq_false (by omega)⟩

theorem oneEast : emptyEast one 0 := by
  intro i l
  exact decide_eq_false (by omega)

theorem oneBeacon : Flow.Beacon one 0 := by
  have e (t : Nat) (i : Int) (l : 0<i) : right one t i=false := by
    induction t generalizing i with
    | zero => rw [Switch.Register.start];exact oneEast _ l
    | succ t ih =>
      rw [Switch.Register.advance,ih _ l,ih _ (by omega),ih _ (by omega)]
      rfl
  intro t
  induction t with
  | zero => rw [Switch.Register.start];rfl
  | succ t ih =>
    rw [Switch.Register.advance,ih,e t _ (by decide),e t _ (by decide)]
    rfl

theorem oneClock : Clock one 64 := by
  have q : Suffix one 0 (-14) (2^14) := by
    intro k
    rw [start,one,Nat.testBit_two_pow]
    simp only [decide_eq_decide]
    omega
  have v := q.after 64
  rw [show walk (2^14) 64=2^14 by decide +kernel,Nat.zero_add] at v
  refine ⟨by decide,by decide,?_⟩
  intro i l
  have y := v (i+14).toNat
  rw [←q,show (-14:Int)+↑(i+14).toNat=i by omega,same,start] at y
  exact y

theorem fixed : Valid root 0 64 := ⟨oneEast,oneHigh,oneBeacon,oneClock⟩

theorem available (k : Nat) : Fresh root 0 64 k := by
  have z := fixed.deep k
  change root.pos 0 64 k<0
  omega

def tape (k : Nat) (bs : List Bool) := load root 0 64 k bs

theorem written (k : Nat) (bs : List Bool) :
    Image root (tape k bs) 0 64 k bs := compile fixed (available k) bs

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
