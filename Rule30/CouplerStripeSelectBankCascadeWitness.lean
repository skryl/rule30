import Rule30.CouplerStripeSelectBankCascadePhysics

/-! Between two successive trigger pulses a receiver can
count a different parity of pulses when its sender is inverted.
Otherwise two equal half sums would prevent the receiver's flip. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t n : Nat} {f : Nat → Bool}

theorem fourth (n : Nat) : interval n%4=0 := by
  unfold interval Strip.Head.Train.Compare.Order.Bridge.Bank.span
  omega

theorem differs (d : Flips x s (n+1) f) (l : settledAt x s (n+1)≤t) (p : t%4=3) :
    ∃u,t≤u ∧ u<t+interval n ∧ u%4=3 ∧ delta f u≠delta f (u+interval n) := by
  apply Classical.byContradiction
  intro bad
  have e (u : Nat) (a : t≤u) (b : u<t+interval n) (c : u%4=3) :
      delta f u=delta f (u+interval n) :=
    Classical.byContradiction fun q => bad ⟨u,a,b,c,q⟩
  have w (k : Nat) (a : 4*k≤interval n) :
      (f (t+4*k) ^^ f (t+4*k+interval n))=(f t ^^ f (t+interval n)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := e (t+4*k) (by omega) (by omega) (by omega)
      unfold delta at h
      rw [Nat.mul_succ,←Nat.add_assoc,show t+4*k+4+interval n=t+4*k+interval n+4 by omega,
        ←ih (by omega)]
      exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → (b ^^ d)=(a ^^ c) by decide)
        _ _ _ _ h
  have k := fourth n
  have z := w (interval n/4) (by omega)
  rw [show 4*(interval n/4)=interval n by omega,Nat.add_assoc,←double,d t l] at z
  exact (show ∀a b : Bool,(b ^^ !a)≠(a ^^ b) by decide) _ _ z

def duration (x : Row) (s u n : Nat) := arrive x s (u+4) n-arrive x s u n

theorem durationShift (h : Loaded x s) (l : settledAt x s n≤t) :
    duration x s (t+interval n) n=duration x s t n := by
  rw [duration,duration,show t+interval n+4=t+4+interval n by omega,
    arriveShift h (by omega),arriveShift h l]
  omega

theorem durationCycle (h : Loaded x s) (l : settledAt x s (n+1)≤t) :
    duration x s (t+interval (n+1)) n=duration x s t n := by
  rw [duration,duration,show t+interval (n+1)+4=t+4+interval (n+1) by omega,
    arriveCycle h (by omega),arriveCycle h l]
  omega

theorem moving (h : Loaded x s) (l : settledAt x s n≤t)
    (e : delta (atArrival x s n) t≠delta (atArrival x s n) (t+interval n)) :
    0<duration x s t n := by
  have g := monotone h t n
  have b : arrive x s t n≠arrive x s (t+4) n := by
    intro z
    apply e
    unfold delta atArrival prior
    rw [show t+interval n+4=t+4+interval n by omega,
      arriveShift h l,arriveShift h (by omega),z,Bool.xor_self,Bool.xor_self]
  unfold duration
  omega

end Rule30.WriteChain.Select.Bank.Cascade
