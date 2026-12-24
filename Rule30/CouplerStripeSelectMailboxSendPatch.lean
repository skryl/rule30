import Rule30.CouplerStripeSelectMailboxSendChannel

/-! The two gate inputs are literal, even when the sender is arbitrarily delayed. The incoming bit is also exposed, but can affect the preparation to its west. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed displacement)
open Rule30.WriteChain.Bank.Degree (Word)

namespace Send

def offset (n : Nat) : Int := ↑(tap n)-29

theorem align (m n : Nat) :
    displacement (whenAt m) n+offset n=gap (slot m) := by
  unfold displacement offset gap whenAt date scan front
  omega

theorem copy (m n : Nat) (w : Word) (c a b : Bool) (i : Int)
    (l : front (slot m)≤i) :
    build m n w c a b (offset n+i)=src (slot m) c a b i := by
  have e : displacement (pipe m c).time n+(offset n+i)=(pipe m c).distance+i := by
    rw [←Int.add_assoc];exact congrArg (·+i) (align m n)
  rw [build,Strip.Head.Train.Compare.Order.Bridge.Bank.copy _ _ _ _ _ (by rw [e];change 0<gap (slot m)+i;unfold gap;omega),
    e,show (pipe m c).distance+i-(pipe m c).distance=i by omega]

theorem finite (m n : Nat) (w : Word) (c a b : Bool) (i : Int) :
    (i≤ -28*↑(whenAt m) → build m n w c a b i=Carrier.background i) ∧
    (offset n+6<i → build m n w c a b i=false) := by
  refine ⟨Strip.Head.Train.Compare.Order.Bridge.Bank.west (loaded _ _ _ _ _ _) i,?_⟩
  intro l
  have h : front (slot m)<i-offset n := by unfold front;omega
  rw [show i=offset n+(i-offset n) by omega,copy _ _ _ _ _ _ _ (by omega),src,
    (launch _ _ (single _ _)).2 _ h,Logic.blank _ _ _ (Or.inr (by omega))]

theorem pins (m n : Nat) (w : Word) (c a b : Bool) :
    let x := build m n w c a b
    x (offset n+5)=a ∧ x (offset n+6)=b ∧ x (↑(tap n)-2*↑(whenAt m))=c := by
  dsimp only
  rw [copy _ _ _ _ _ _ _ (by unfold front;omega),copy _ _ _ _ _ _ _ (by unfold front;omega),
    show (↑(tap n):Int)-2*↑(whenAt m)=offset n+front (slot m) by
      unfold offset whenAt front date scan;omega,copy _ _ _ _ _ _ _ (Int.le_refl _),edge]
  exact ⟨(gate (tape (slot m) c) a b).1,(gate (tape (slot m) c) a b).2,rfl⟩

theorem fixed (m n : Nat) (w : Word) (c a b : Bool) (i : Int)
    (l : i≠offset n+5) (r : i≠offset n+6) :
    build m n w c a b i=build m n w c false false i := by
  by_cases d : i≤offset n+front (slot m)
  · by_cases e : i=offset n+front (slot m)
    · rw [e,copy _ _ _ _ _ _ _ (Int.le_refl _),copy _ _ _ _ _ _ _ (Int.le_refl _),edge,edge]
    apply Strip.Head.Train.Compare.Order.Bridge.Bank.independent
    have g := align m n
    change i≤ -displacement (whenAt m) n
    unfold gap at g;omega
  have h : front (slot m)<i-offset n := by omega
  rw [show i=offset n+(i-offset n) by omega,copy _ _ _ _ _ _ _ (by omega),
    copy _ _ _ _ _ _ _ (by omega),src,src,(launch _ _ (single _ _)).2 _ h,
    (launch _ _ (single _ _)).2 _ h]
  exact Logic.free a b _ (by omega) (by omega)

end Send

end Rule30.WriteChain.Select.Mailbox
