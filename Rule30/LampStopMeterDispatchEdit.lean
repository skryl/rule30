import Rule30.LampStopMeterDispatchPixel
import Rule30.LampStopMeterDispatchAlarm

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 13000000

/-!
A one-cell intervention on a generated NAND is visible at the
stationary receiver after any number of completed jobs. The diagnostic
trajectory uses only the original row up to the indicated tick, then
ordinary evolution after one pixel is replaced.
-/

namespace Field.Machine.Finite.Beacon.Dispatch

def diagnostic (x : Row) (t : Nat) (j : Int) (b : Bool) (u : Nat) :=
  if u<t then run x u 0 else run (set (run x t) j b) (u-t) 0

def Window (y : Nat → Bool) (s : Nat) (b : Bool) :=
  ∀r : Fin 8,y (s+r.val)=(codeword b).testBit r.val

def Report (y : Nat → Bool) (r : Registers) :=
  let s := due 5 r.pulses r.data-7
  Window y s r.data ∧ ∀u<s, ∀b, ¬Window y u b

variable {L k i r t v : Nat} {p q : Bits} {c b : Bool}

theorem followEdit (f : Program L) (g : Switches)
    (h : Patch.One (g k) v t r b) (l : t≤20) :
    diagnostic (place f g) t (site (edge L (k+1)) t r) b =
      fun u => run (place f (override g k v)) u 0 := by
  funext u
  rw [diagnostic]
  split
  · rename_i d
    have e (s : Nat) (j : Int) (a : j+↑s≤20) :
        run (place f g) s j=run (place f (override g k v)) s j := by
      induction s generalizing j with
      | zero =>
        rw [run,run,place,place,if_pos (by omega),if_pos (by omega)]
      | succ s ih =>
        rw [run,run,Rule30.step,Rule30.step,
          ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    exact e _ _ (by omega)
  · rename_i d
    rw [←Patch.alter f g k h,←run_add,show t+(u-t)=u by omega]

theorem edited (f : Program L) (a : ∀j<k,(p j && q j)=false)
    (h : Patch.One (labels p q k) v t r b) (l : t≤20) (z : Emits v i c) :
    Report (diagnostic (board f p q) t (site (edge L (k+1)) t r) b) (answerAt f k i c) := by
  have g : Quiet p q (override (labels p q) k v) k := by
    intro j e
    exact ⟨if_neg (by omega),a j e⟩
  have m : Emits (override (labels p q) k v k) i c := by
    rw [override,if_pos rfl]
    exact z
  rw [board,followEdit f _ h l]
  exact output f g m

theorem fire (f : Program L) (a : ∀j<k,(p j && q j)=false) :
    Report (diagnostic (board f p q) 8 (latch L k) false) (answerAt f k 4 true) :=
  edited f a (press (p k) (q k)) (by decide) (enabled _ _)

theorem divert (f : Program L) (a : Selected p q k) :
    Report (diagnostic (board f p q) 12 (returnPin L k) true) (answerAt f k 5 false) := by
  have g : Patch.One (labels p q k) diverted 12 81 true := by
    rw [labels,a.1,a.2.1]
    exact redirect
  exact edited f a.2.2 g (by decide) delayed

theorem newSignal (f : Program L) (a : ∀j,(p j && q j)=false) (k : Nat) :
    (∀u b,¬Signal (board f p q) u b) ∧ run (board f p q) 8 (latch L k)=true ∧
      Report (diagnostic (board f p q) 8 (latch L k) false) (answerAt f k 4 true) := by
  refine ⟨silent f a,?_,fire f (fun j _ => a j)⟩
  rw [(generated f p q k).1,a]
  rfl

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
