import Rule30.DoubleRelayBobbinWeaveCounterMoves
import Rule30.DoubleRelayBobbinWeaveCounterPath
import Rule30.DoubleRelayBobbinWeaveCounterFinite

/-! Unbounded instruction-by-instruction simulation of ordinary
two-counter programs by a single fixed finite cell controller.
Zero exits take two passes. Other operations first grow and check,
then use three passes per address bit. The width parameter occurs
only in the simulation relation and the initial encoding. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {Q : Type}

def duration (p : Program Q) (s : Two.Config Q) (k : Nat) :=
  if jump (order p s.pc) s then 2 else 2+3*(k+2)

theorem scan (p : Program Q) (s : Two.Config Q) (k : Nat)
    (e : Room s k) (h : jump (order p s.pc) s=false) (d n : Nat) (l : d+n=k) :
    let a := pack k (pending (order p s.pc) s k d)
    let z := encode (execute (order p s.pc) s) k
    Path (controller p) a z ∧
      iterateSource (Track.step (controller p)) a (3*(n+1))=z := by
  dsimp only
  induction n generalizing d with
  | zero =>
    rw [Nat.add_zero] at l
    subst d
    have b := partition p s k k (by omega)
    have c := distribute p s k k
    have v := write p s k e h
    exact ⟨.cons b (.cons c (.single v)),by
      rw [show 3*(0+1)=2+1 from rfl,iterateSource,b.step,iterateSource,c.step];exact v.step⟩
  | succ n ih =>
    obtain ⟨z,w⟩ := ih (d+1) (by omega)
    have b := partition p s k d (by omega)
    have c := distribute p s k d
    have v := again p s k d (by omega)
    refine ⟨.cons b (.cons c (.cons v z)),?_⟩
    rw [Nat.mul_succ,iterateSource,b.step,iterateSource,c.step,iterateSource,v.step,w]

theorem instruction (p : Program Q) (s : Two.Config Q) (k : Nat)
    (e : Fits s k) (h : ¬Two.stopped p s) :
    Path (controller p) (encode s k) (encode (Two.step p s) (k+1)) ∧
      iterateSource (Track.step (controller p)) (encode s k) (duration p s k)=
        encode (Two.step p s) (k+1) := by
  have a := grow p s k e h
  have b := room s k e
  rw [←execute_eq p s h,duration]
  cases u : jump (order p s.pc) s with
  | true =>
    have z := zeroExit p s _ b u
    refine ⟨.cons a (.single z),?_⟩
    rw [if_pos rfl,iterateSource,a.step]
    exact z.step
  | false =>
    have v := enter p s _ b u
    obtain ⟨z,w⟩ := scan p s _ b u 0 (k+1) (by omega)
    refine ⟨.cons a (.cons v z),?_⟩
    rw [if_neg (by decide),Nat.add_comm 2,iterateSource,a.step,iterateSource,v.step]
    exact w

theorem simulation (p : Program Q) (s : Two.Config Q) (k : Nat) (h : Fits s k) :
    Safe (controller p) (encode s k) ∧
    (Halts (Track.step (controller p)) (·=[]) (encode s k) ↔
      Halts (Two.step p) (Two.stopped p) s) :=
  transfer p (controller p) encode Fits (fun s k _ => present s k)
    (fun s k _ => localHalt p s k)
    (fun s k e u => ⟨nextFits p s k e,(instruction p s k e u).1⟩) s k h

def input (s : Two.Config Q) := encode s (s.x+s.y)

theorem fits_input (s : Two.Config Q) : Fits s (s.x+s.y) := by
  have e (j : Nat) : j<width j := by
    induction j with
    | zero => decide
    | succ j ih => rw [width_double];omega
  have := e (s.x+s.y)
  unfold Fits
  omega

theorem correct (p : Program Q) (s : Two.Config Q) :
    Safe (controller p) (input s) ∧
    (Halts (Track.step (controller p)) (·=[]) (input s) ↔
      Halts (Two.step p) (Two.stopped p) s) :=
  simulation _ _ _ (fits_input s)

end Rule30.DoubleRelay.Bobbin.Weave.Counter
