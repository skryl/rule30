import Rule30.TrackFlagSliceReader

/-! A single finite-state test of the exact consecutive suffix,
cold at the start of every query. Either fixed interpreter works
uniformly over all compiled two-counter tables and inputs. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Slate.Shift (strobe)
open TrackFlag.Glide (firstRule)
open DoubleRelay.Bobbin.Track
open Solo (Stamp stamp)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1700000

def listen (p : CTS.Program) (m : Nat) (g : Nat → Bool) (r t : Nat) :=
  if Cluster.horizon m r≤t then answer p m (fun i => g (i-r)) t else false

theorem atTick {p : CTS.Program} (a : Stamp p) (w : Word) (m t : Nat) :
    test p (suffix m (trace p w m) t)=Cluster.query p m (trace p w m) t :=
  (replay p m (trace p w m) t).trans (agrees a w m t)

theorem online {p : CTS.Program} (a : Stamp p) (w : Word) (m r t : Nat) :
    listen p m (fromTick (trace p w m) r) r t=
      Cluster.listen p m (fromTick (trace p w m) r) r t := by
  rw [listen,Cluster.agrees]
  split
  · rename_i l
    rw [answer,←since l,atTick a]
  rfl

theorem safe {p : CTS.Program} (a : Stamp p) (w : Word) (m r t : Nat) :
    listen p m (fromTick (trace p w m) r) r t=true →
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [online a]
  exact Cluster.safe a w m r t

theorem tail {p : CTS.Program} (a : Stamp p) (w : Word) (m r cut : Nat) :
    (∃t,cut<t ∧ listen p m (fromTick (trace p w m) r) r t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [online a]
  exact Cluster.tail a w m r cut

theorem criterion {p : CTS.Program} (a : Stamp p) (w : Word) (m cut : Nat) :
    (∃t,cut<t ∧ test p (suffix m (trace p w m) t)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  have z : Cluster.horizon m 0=0 := by
    unfold Cluster.horizon
    have := Cluster.smaller (m+1) 0
    omega
  have h := Cluster.tail a w m 0 cut
  dsimp only at h
  simp only [Cluster.agrees,z,Nat.zero_le,if_true] at h
  simp only [atTick a]
  exact h

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (m cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    let f := Cluster.input (strobe Fixed.source) m x
    (∃t,cut<t ∧ test Fixed.source (suffix m f t)=true) ↔
      Two.CM.Terminates p s :=
  (criterion (stamp (firstRule Fixed.P)) _ m cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (m cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    let f := Cluster.input (strobe Twin.Fixed.program) m x
    (∃t,cut<t ∧ test Twin.Fixed.program (suffix m f t)=true) ↔
      Two.CM.Terminates p s :=
  (criterion (stamp (firstRule Twin.Fixed.P)) _ m cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Slice
