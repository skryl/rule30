import Rule30.TrackQuorumBankDirect

/-! One stationary raw bit per date, with no tap calibration even at
startup. A true result is unique, at the actual terminal Queue launch.
The receiver performs external local Rule 30 updates and uses growing
memory. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

theorem commissioned (p : CTS.Program) (w : Word) (k : Nat) :
    first p (trace p w) k=discover p (trace p w) k := by
  apply Bool.eq_iff_iff.mpr
  rw [firstHit,discovery,trace,pair,Probe.learned]

theorem checked (p : CTS.Program) (w : Word) (t : Nat) :
    detect p (input (trace p w) t)=true ↔ verified p (trace p w) t := by
  have h : hit p (trace p w) t=ready p (trace p w) t := by
    simp only [hit,ready,commissioned]
  rw [finiteInput,direct,h,Bool.and_eq_true,result,verified]

theorem equivalent (P w : Word) (a : ∃v,w=true::v) (t : Nat) :
    let p := Shape.table P
    detect p (input (trace p w) t)=true ↔ alarm p (trace p w) t := by
  dsimp only
  rw [checked,←inspectBit]
  exact exact P w a t

theorem terminal (P w : Word) (a : ∃v,w=true::v) (t : Nat)
    (h : detect (Shape.table P) (input (trace (Shape.table P) w) t)=true) :
    let p := Shape.table P
    (∃k,opening p w k t ∧ line p w k=[]) ∧
    ∀u,detect p (input (trace p w) u)=true → t=u := by
  have b := (equivalent P w a t).mp h
  refine ⟨?_,fun u c => unique (Shape.table P) w b ((equivalent P w a u).mp c)⟩
  obtain ⟨v,rfl⟩ := a
  exact actual b

theorem directQueue (P w : Word) (a : ∃v,w=true::v) :
    let p := Shape.table P
    (∃t,detect p (input (trace p w) t)=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  (exists_congr (equivalent P w a)).trans (universal P w a)

theorem fixedDirect (M : Two.CM.Table) (s : Two.CM.State) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program M) (Two.CM.start M s))
    (∃t,detect Fixed.source (input (sample x) t)=true) ↔ Two.CM.Terminates M s :=
  (exists_congr (fun t => (checked Fixed.source _ t).trans (inspectBit ..).symm)).trans
    (fixedVerified M s)

theorem twinDirect (M : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program M) (Two.CM.start M s)
    (∃t,detect Twin.Fixed.program (input (sample x) t)=true) ↔ Two.CM.Terminates M s :=
  (exists_congr (fun t => (checked Twin.Fixed.program _ t).trans (inspectBit ..).symm)).trans
    (twinVerified M s)

end Rule30.TrackQuorum.Bank
