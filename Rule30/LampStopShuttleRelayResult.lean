import Rule30.LampStopShuttleRelay

/-! A single statement for the fresh Sail displays, the all-time
exhaustion detector, arbitrary complete record replacements and
the initial probe lower bound for the padded loader. -/
namespace Rule30.LampStop.Shuttle.Relay
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2700000

def index (n l : Nat) (i : Int) := Loom.packet (Sail.width l n) i/8/2-1

theorem localAt (n : Nat) (a c : Word) (b e : Bool) (i : Int)
    (h : index n (a++b::c).length i≠a.length) :
    (Sail.code n).row (a++b::c) i=(Sail.code n).row (a++e::c) i := by
  apply (family _ n).exterior _ _ _ _ rfl
  unfold index Loom.packet at h
  unfold Record.focus Record.cut
  omega

theorem probes (n : Nat) (bs : Word) (sites : List Int) (l : sites.length<bs.length) :
    ∃ cs : Word,cs.length=bs.length ∧
      (∀ i∈sites,(Sail.code n).row bs i=(Sail.code n).row cs i) ∧
      (pulse.eventually ((Sail.code n).row cs) ↔ ¬pulse.eventually ((Sail.code n).row bs)) :=
  probesFor (Sail.code n) (index n) (localAt n) (fun w => Sail.detects w n) bs sites l

theorem result {n : Nat} (a : 1≤n) (bs : Word) :
    let x := (Sail.code n).row bs
    let l := bs.length
    (∀ e≤4,project (run x (calendar l e)) l n e=
      iterateSource CTS.next (source bs) (Code.elapsed (source bs) e)) ∧
    (∀ t≤calendar l 4,¬pulse.fires (run x t)) ∧
    (∀ t,pulse.fires (run x t) ↔ Sail.date l n≤t ∧
      (t-Sail.date l n)%17=0 ∧ Halts CTS.next CTS.halted (source bs)) ∧
    (pulse.eventually x ↔ Halts CTS.next CTS.halted (source bs)) ∧
    (∀ sites : List Int,sites.length<l →
      ∃ cs : Word,cs.length=l ∧ (∀ i∈sites,x i=(Sail.code n).row cs i) ∧
        (pulse.eventually ((Sail.code n).row cs) ↔ ¬pulse.eventually x)) ∧
    (∀ cs : Word,l=cs.length →
      (∀ e≤4,let c := source (if e<2 then bs else cs)
        project (changed n bs cs (calendar l e)) l n e=
          iterateSource CTS.next c (Code.elapsed c e)) ∧
      (∀ t,pulse.fires (changed n bs cs t) ↔ Sail.date l n≤t ∧
        (t-Sail.date l n)%17=0 ∧ Halts CTS.next CTS.halted (source cs))) :=
  ⟨shown a bs,Sail.silent a bs,Sail.train bs n,Sail.detects bs n,probes n bs,
   fun cs q => ⟨displayed a bs cs q,train n bs cs q⟩⟩

end Rule30.LampStop.Shuttle.Relay
