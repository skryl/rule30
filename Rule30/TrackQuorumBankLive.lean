import Rule30.TrackQuorumBankPoint

/-! One step of the live receiver accepts the next raw site-zero
bit. After initialization there is no absolute tick argument,
query of the installed word, or second measurement. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

structure Device where
  east : Nat
  reader : Probe.Reader

def beginAt (p : CTS.Program) (f : Stream) (s : Nat) : Device :=
  ⟨state p still f (s+1),Probe.beginAt (restore p f) s⟩

def advance (p : CTS.Program) (z : Bool) (d : Device) : Device :=
  ⟨update z d.east,Probe.live p (z,d.east.testBit 0) d.reader⟩

def iterate (p : CTS.Program) (f : Stream) (s : Nat) : Nat → Device
  | 0 => beginAt p f s
  | n+1 => advance p (f (s+n+1)) (iterate p f s n)

def sounds (p : CTS.Program) (d : Device) :=
  d.reader.wait=some 0 ∧ Probe.delay p d.reader.view=none

theorem nextState (p : CTS.Program) (f : Stream) (t : Nat) :
    state p still f (t+1)=update (f t) (state p still f t) := by
  rw [state,still,still,Nat.sub_zero,Nat.shiftRight_zero]

theorem online (p : CTS.Program) (f : Stream) (s n : Nat) :
    iterate p f s n=⟨state p still f (s+n+1),Probe.iterate p (restore p f) s n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih,advance,Nat.add_succ s n,nextState,Probe.iterate]
    rfl

theorem ring (p : CTS.Program) (f : Stream) (s n : Nat) :
    sounds p (iterate p f s n) ↔ Probe.ring p (restore p f) s n := by
  rw [online,Probe.online,sounds]
  constructor
  · exact fun h => Probe.finish h.1 h.2
  rintro ⟨h,q⟩
  refine ⟨h,?_⟩
  rw [Probe.clock,h,Probe.tick] at q
  cases d : Probe.delay p (Probe.meter (restore p f) s n) <;> simp [d] at q ⊢

theorem reading (p : CTS.Program) (f : Stream) (t : Nat) :
    alarm p f t ↔ ∃k n,Probe.found p (restore p f) k ∧ t=Clock.boot p k+n ∧
      sounds p (iterate p f (Clock.boot p k) n) := by
  simp only [alarm,Probe.alarm,ring]

theorem liveSpace (p : CTS.Program) (w : Word) (s n : Nat) :
    let f := sample ((Queue.code p).row w)
    (iterate p f s n).east<2^((Queue.data p).length+1+(s+n+1)) := by
  dsimp only
  rw [online]
  exact usage ..

theorem finite (p : CTS.Program) (w : Word) (s n : Nat) (l : Probe.extent p w≤s) :
    let d := iterate p (sample ((Queue.code p).row w)) s n
    d.reader.view.high=Probe.size (s+n) (Probe.extent p w) ∧
    ∀j,d.reader.view.high<j → d.reader.view.data j=Probe.blank := by
  dsimp only
  rw [online,Probe.online,pair]
  exact ⟨congrArg Probe.Meter.high (Probe.streaming (Probe.edge p w) l n),
    fun j q => Probe.finite (Probe.edge p w) l n j q⟩

end Rule30.TrackQuorum.Bank
