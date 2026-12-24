import Rule30.BobbinLogicDepthCarryTell

/-! Each positive launch on the blank seed reaches a unique announcement. The observation remains exact for every extension behind its marker. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

def Announced (z : Row) (s t q d : Nat) :=
  Scan z s t ∧
  (∀r, Reported z s t r ↔ r=q+t) ∧
  (∀r, trail z s t r=↑r+atDepth (d+2)) ∧
  Report z q t d ∧ Tell z q t d

theorem atRank {z : Row} (k n : Nat) (g : Admits false false (depth false false k) z) :
    Announced z (beginAt k n) (Launch.duration k) (resetTick k n) (depth false false k) := by
  have a := Launch.first k n
  have h := g
  rw [← (selected k n).2] at h
  refine ⟨sameScan a h,fun r => (sameContact a h r).trans (alarm k n r),?_,
    (raw k n g).1,tell k n g⟩
  intro r
  rw [(sameLine a h r).1,track a,(selected k n).2]

theorem everyScan {s t : Nat} (h : Seen s t) :
    let d := Launch.distance s t
    ∃q : Nat,s+t+1<q ∧ Notice s t q ∧
      ∀z : Row,Admits false false d z → Announced z s t q d := by
  obtain ⟨k,n,rfl,rfl⟩ := (classify _ _).mp ((Launch.event _ _).mp h)
  dsimp only
  rw [(selected k n).2]
  have g := Input.early k
  refine ⟨resetTick k n,by unfold resetTick;omega,(noticeIff k n _).mpr rfl,?_⟩
  exact fun _ f => atRank k n f

/-- Four input cells can realize any combination in the observation
window. The same row does so again sixteen visits later. -/
theorem table (k n : Nat) (u x y z : Bool) :
    let d := depth false false k
    let t := Launch.duration k
    ∃w : Row,Range.RangeOf Launch.seed w d 4 ∧
      ∀j : Nat,let i := n+16*j
        let q := resetTick k i
        let r := q+t
        Announced w (beginAt k i) t q d ∧
          atSite w (r-2) (d+1)=u ∧ atSite w (r-2) (d+2)=x ∧
          atSite w (r-2) (d+3)=y ∧ atSite w (r-2) (d+4)=z ∧
          atSite w r (d+4)=(z ^^ gate u x y) := by
  let d := depth false false k
  let p := period k
  let t := Launch.duration k
  have l : 2≤t := by have h := minimum k;unfold t Launch.duration Trace.time lag;omega
  obtain ⟨w,g,h,_⟩ := assignments Launch.seed p n (p+(t-2)) d u x y z
  have a : Admits false false d w := Range.allowed (fun _ _ => rfl) g
  refine ⟨w,g,?_⟩
  intro j
  let i := n+16*j
  have m := again (replay (Trace.rank false false k).2.2 a n j) h
  have e (v : Nat) : cell (epoch w p (2*i+1)) (p+(t-2)) v =
      atSite w (resetTick k i+t-2) v := by
    rw [atEpoch,show resetTick k i+t-2=p*(2*i+1)+(p+(t-2)) by unfold resetTick beginAt p;omega]
  have b := (e _).symm.trans m.enable
  have c := (e _).symm.trans m.drive
  have f := (e _).symm.trans m.compare
  have v := (e _).symm.trans m.old
  refine ⟨atRank k i a,b,c,f,v,?_⟩
  have r : Report w (resetTick k i) t d := (raw k i a).1
  have q := r.2
  dsimp only [setting] at q
  rw [b,c,f,v] at q
  exact q

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
