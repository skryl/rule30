import Rule30.DoubleRelayBobbinScriptLatchSweep

/-! A short block gives h+3 ordinary regions and one substitution region. A long block gives h+4 ordinary regions and one substitution region, causing a pulse if the preceding block was also long. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Track (machine thin halve thin_length)
open Weave (Machine State start clock)

def lows (h : Nat) (m : Meter) (n : Nat) : Meter :=
  ⟨min (h+5) (m.gap+n),m.previous,m.hits⟩

theorem low_succ (h : Nat) (m : Meter) (n : Nat) :
    lows h (record h m false) n=lows h m (n+1) := by
  simp only [lows,record,Bool.false_eq_true,if_false,Meter.mk.injEq]
  exact ⟨by omega,True.intro,True.intro⟩

def sourceAt (P w : Word) := start (machine P).compile (false,w)

theorem sequence (h : Nat) (P w : Word) (r t : Nat) (hp : P≠[])
    (e : w.length=2^r*(4*t+1)) (m : Meter) :
    watch h (sourceAt P w) (false,m) (clock (machine P).compile (false,w) (r+2))=
      (false,record h (lows h m (r+1)) true) := by
  induction r generalizing w m with
  | zero =>
    have d : w.length=4*t+1 := by simpa using e
    have nw : w≠[] := List.length_pos_iff.mp (by omega)
    have nt : thin w≠[] := List.length_pos_iff.mp (by rw [thin_length,d];omega)
    rw [sourceAt,Track.Timing.clock_succ,watch_add,cycle _ _ _ _ _ hp nw,
      Weave.step,Machine.exactly,halve,d,
      decide_eq_true (by omega : (4*t+1)%2=1),clock,clock,Weave.state,Nat.zero_add,
      cycle _ _ _ _ _ hp nt]
    rfl
  | succ r ih =>
    have d : w.length=2*(2^r*(4*t+1)) := by
      rw [e,Nat.pow_succ,Nat.mul_comm (2^r),Nat.mul_assoc]
    have nw : w≠[] := List.length_pos_iff.mp (by rw [e];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega))
    have f : (thin w).length=2^r*(4*t+1) := by rw [thin_length,d];omega
    rw [sourceAt,Nat.succ_add,Track.Timing.clock_succ,watch_add,
      cycle _ _ _ _ _ hp nw,Weave.step,Machine.exactly,halve,
      decide_eq_false (by omega : ¬ w.length%2=1),←sourceAt,ih _ f,low_succ]

def rank (h : Nat) (b : Bool) := if b then h+3 else h+2
def scored (before after : Bool) (k : Nat) :=
  (false,Meter.mk 0 after (k+if before && after then 1 else 0))

theorem score (h : Nat) (P w : Word) (hp : P≠[]) (before after : Bool) (k : Nat)
    (e : w.length%2^(rank h after+2)=2^(rank h after)) :
    watch h (sourceAt P w) (false,⟨0,before,k⟩)
        (clock (machine P).compile (false,w) (rank h after+2))=scored before after k := by
  let r := rank h after
  have l : w.length=2^r*(4*(w.length/2^(r+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(Track.quarters r).1]
    exact (Nat.div_add_mod _ _).symm.trans (by rw [e])
  rw [sequence _ _ _ _ _ hp l]
  have z : decide (min (h+5) (0+(r+1))=h+4)=after := by
    unfold r rank
    cases after <;> simp <;> omega
  simp only [record,lows,if_true,z,scored]

end Rule30.DoubleRelay.Bobbin.Script.Latch
