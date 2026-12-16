import Rule30.TrackLyricWestRun

/-! The tap-free path and the one-register reader are fixed for every
source program and initial state. The register starts with a constant.
The remaining observer memory is an unbounded integer, so this is not
a bounded-window detector. -/
namespace Rule30.TrackLyric.West.Slots
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1300

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    reports Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (universal Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    reports Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (universal Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem initialized (p : CTS.Program) (f : Nat → Bool) :
    register p f 0=1024*period p := by
  rw [register,exponent,stage,slot,base,span,block]
  have h : Nat.log2 1=0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ ((Nat.log2_lt (by decide : 1≠0)).mpr (by decide)))
  simp only [Nat.zero_add,Nat.add_zero,h,Bool.toNat_false,Nat.mul_one,
    Nat.mul_zero,Nat.pow_one]
  omega

theorem uniqueHigh (p : CTS.Program) (x : Row) (h : reports p x) :
    ∃t,rings p (signal p x) t ∧ run x t (path p t)=true ∧
      ∀s,rings p (signal p x) s → s=t := by
  obtain ⟨t,r⟩ := h
  exact ⟨t,r,(physical r).2,fun _ s => single s r⟩

theorem pathOnly (p : CTS.Program) (t : Nat) :
    let z := (t/period p).log2/8
    let u := z/(64*period p)
    let q := u/2^(u.log2/2+1)-1
    path p t=(Queue.panel p).source-↑(z%(64*period p*2^((q+1).log2+1)))-1+t := rfl

end Rule30.TrackLyric.West.Slots
