import Rule30.ComplexityThirtyEntrance

/-! Compose the 13,046-ray finite checks with both unbounded parts of the
sensor. Each strip shares a boundary state with the next one. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 2400
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon

def historyBits := Horizon.word 10116 prefixBits
def active (s : Tape) := Rec.concat fieldBits.testBit 13046
  (Repeat.unscan historyBits.reverse s)

theorem under : prefixBits < 4^10116 := by decide +kernel

theorem sizes : ∀i : Fin 59, inputSize i.val ≤ outputSize i.val := by decide +kernel

variable {x s : Tape} {n : Nat}

theorem checkFull {w a b m u k : Nat} (hk : m≤k) (hw : 2≤w) (win : Window x n w a.testBit)
    (h : Horizon.Seen x n m u) (ok : Horizon.check w a m u (k-m) b=true) :
    Horizon.Seen x (n+w) k b := by
  have e := Horizon.checked hw win h ok
  rw [Nat.add_sub_of_le hk] at e
  exact e

theorem response (i : Fin 59) (ok : verify i.val=true)
    (h : Seen x n (inputSize i.val) (input i.val)) (d : drop x n=active s) :
    Weight.State (steps x 10116) (n+13046) (held i.val) (Wave.Balance.label (port i.val)) ∧
    drop (steps x 10116) (n+13046)=s := by
  rw [active] at d
  obtain ⟨win,t⟩ := Stage.unpack d
  unfold verify at ok
  have e := checkFull (sizes i) (by decide : 2≤13046) win h ok
  rw [outputSize,output] at e
  obtain ⟨p,q⟩ := Horizon.separate e under
  rw [withTail] at q
  obtain ⟨a,b⟩ := Horizon.separate q (fits _)
  have y := p.future
  rw [Future,Horizon.length_word] at y
  refine ⟨⟨(seen _ _ _).mp a,⟨(exact_word _).mp b⟩⟩,?_⟩
  rw [Repeat.before,y,t,historyBits,Repeat.packed]

def setup (s : Tape) := entrance (active (Wave.Balance.pack 9 126 s))

theorem stage (i : Fin 59) (ok : verify i.val=true) (hn : 2≤n)
    (h : Running x n (pos i.val) false) (d : drop x n=setup s) :
    Running (steps x 30252) (n+45384) (held i.val+Wave.Balance.extra 9 126 (port i.val))
      (Wave.Balance.signal (port i.val)) ∧
    drop (steps x 30252) (n+45384)=s := by
  obtain ⟨a,b⟩ := receive hn h d
  obtain ⟨p,q⟩ := response i ok a b
  have z := Wave.Balance.run 9 126 (by omega) p q
  rw [←steps_add,←steps_add,Nat.add_assoc n,Nat.add_assoc n] at z
  exact z

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
