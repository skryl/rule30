import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkRelay

/-! Four successive messages reach one moving receiver.
The last gap can be arbitrarily large, and selects the
Boolean operation on the two previous inputs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray)

variable {w : Tape} {k d : Nat} {z a b c : Bool}

theorem first (f : w k=some z) (v : Bool) (y : Row) :
    ray (prepare v w y) 1 (output k)=(!z) := by
  have h := raw v w y k
  rw [f] at h
  rw [Carrier.advance,show output k-2=upper k-1 by unfold output;omega,
    show output k-1=upper k by unfold output;omega]
  cases z <;> simp [ray,Rule30.run,h.1,h.2,localRule]

theorem adjacent (f : w k=some z) (g : w (k+1)=some a) : Next w k 1 z a :=
  ⟨by decide,f,g,fun _ _ _ => by omega⟩

theorem reach (f : w k=some z) (g : w (k+1)=some a) (h : Next w (k+2) d b c)
    (v : Bool) (y : Row) :
    ray (prepare v w y) (4*d+9) (output k)=(op d a b ^^ c) := by
  have m := install (z:=z) (k:=k+2) (m:=17) (by omega) (by decide)
    h.here (by simpa using g : w (k+2-1)=some a) (fun _ => ⟨by omega,by simpa using f⟩) v y
  have e := (outcomes (pair h v y) m).2.2
  rwa [move,show upper (k+2)-1+18=output k by unfold output upper;omega] at e

theorem series (f : w k=some z) (g : w (k+1)=some a) (h : Next w (k+2) d b c)
    (v : Bool) (y : Row) :
    let x := prepare v w y
    let j := output k
    ray x 1 j=(!z) ∧ ray x 5 j=(z == a) ∧ ray x 9 j=(a == b) ∧
    ray x (4*d+9) j=(op d a b ^^ c) := by
  exact ⟨first f v y,localRead (adjacent f g) v y,
    relay (adjacent g h.here) f v y,reach f g h v y⟩

theorem inputs (f : w k=some z) (g : w (k+1)=some a) (h : Next w (k+2) d b c)
    (v : Bool) (y : Row) :
    let x := prepare v w y
    ray x (4*d+1) (output (k+2))=(b == c) ∧
    ray x (4*d+5) (output (k+1))=(b == c) ∧
    ray x (4*d+9) (output k)=(op d a b ^^ c) :=
  ⟨localRead h v y,relay h g v y,reach f g h v y⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
