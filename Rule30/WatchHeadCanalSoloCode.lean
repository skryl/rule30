import Rule30.WatchHeadCanalSoloLimit

/-! No comparison, masking, header-dependent polarity or second
tap is required for occupancy at a canonical launch. The observation
still requires the actual launch address and time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
open Fast (Clock)
open Compass.Pulse (Word)
open Unison (tapeAt)
variable (q : Clock)

theorem packed (j : Nat) (b : Bool) (w : Word) :
    Queue.launch j (b::w)=(if b then 2^(j+1) else 0)+2^j+2^(j+2)*(1+2*Queue.body w) := by
  cases b with
  | false => rw [Unison.low];simp
  | true =>
    rw [Unison.shift,Nat.pow_succ 2 (j+1),Nat.mul_assoc,if_pos rfl,
      show 2+Bool.toNat true+4*Queue.body w=2*(1+2*Queue.body w)+1 by simp;omega,
      Nat.mul_succ]
    omega

theorem contains {k : Nat} (h : Ready q k) (w : Word) :
    q.row (Queue.launch (3*k) w) (pin q k)=false ↔ w=[] := by
  cases w with
  | nil =>
    rw [Queue.vacant]
    exact iff_of_true (by simpa only [bit,Nat.zero_add] using h.1) rfl
  | cons b w =>
    have e : bit q k (if b then m k else 0)=false := by
      cases b
      · exact h.1
      simpa only [Nat.zero_add] using h.2
    rw [bit,pin,m] at e
    rw [packed,pin,q.stride,e,Bool.false_xor,decide_eq_true (by omega)]
    simp

variable (p : CTS.Program) (w : Word)

def board (n : Nat) := Flare.Focus.age (finite q n) (Queue.launch 0 w)
def full := Flare.Focus.age (limit q) (Queue.launch 0 w)
def site (k : Nat) := pin q k+↑(q.P*Unison.elapsed p w k)
def low (x : Row) (k : Nat) := run x (q.P*Unison.elapsed p w k) (site q p w k)=false

theorem finiteTime (n k : Nat) (l : k<n) :
    low q p w (board q w n).x k ↔ tapeAt p w k=[] := by
  change (board q w n).row (Unison.elapsed p w k) (q.tap (3*k+2))=false ↔ _
  rw [board,Flare.Focus.aged,Unison.absolute]
  have h := contains (finite q n) (tuned q l) (tapeAt p w k)
  rw [pin,finite,Flare.Focus.location] at h
  exact h

theorem simultaneous (k : Nat) :
    low q p w (full q w).x k ↔ tapeAt p w k=[] := by
  change (full q w).row (Unison.elapsed p w k) (q.tap (3*k+2))=false ↔ _
  rw [full,Flare.Focus.aged,Unison.absolute]
  have h := contains (limit q) (every q k) (tapeAt p w k)
  rw [pin,limitTap] at h
  exact h

theorem hardware (h : q.Loaded p) (n : Nat) :
    (board q w n).Loaded p ∧ (full q w).Loaded p :=
  ⟨Flare.Focus.agedLoaded _ _ (Flare.Focus.agedLoaded _ _ h),
    Flare.Focus.agedLoaded _ _ (loaded q h)⟩

theorem bobbin (u : Word) (k : Nat) :
    let y := Unison.input u
    let r := Unison.bobbin
    low Unison.origin r y (full Unison.origin y).x k ↔ Unison.tape u k=[] :=
  simultaneous ..

theorem late {k : Nat} (g : tapeAt p w k=[]) (t : Nat) :
    ∃r,t<q.P*Unison.elapsed p w r ∧ low q p w (full q w).x r := by
  have h (r : Nat) : r≤q.P*Unison.elapsed p w r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have a : q.P*Unison.elapsed p w r<q.P*Unison.elapsed p w (r+1) :=
        Unison.chronological ..
      omega
  exact ⟨k+(t+1),Nat.lt_of_lt_of_le (by omega) (h _),
    (simultaneous ..).mpr (Unison.recurrent p w g _).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
