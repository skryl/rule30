import Rule30.TrackReturnGate

/-! At every size choose the context, optional extra full periods
and station distance. Only then choose the varying bit. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


open Solo.Gate (port)
open Queue.Flare.Focus.Path (elapsed)
variable {h : Nat} (v : Batch h) (m n : Nat)

theorem Batch.shared :
    let T := v.capture m
    let J := port T n
    ∀b,
      let w := v.word b
      let c := v.computer b m n
      let E := elapsed table (Weave.input w)
      let d := v.early b
      let i := v.point b m n
      let k := index h
      c.P=2^96 ∧ c.tap (3*k+1)+↑T=J ∧ c.P*E k<d ∧ d<c.P*E (k+1) ∧ d<T ∧
      (queue payload w k).head?=some (!b) ∧ run c.x d i=b ∧
      run c.x T J=b ∧ (∀z : Row,(∀j>i,z j=run c.x d j) → run z (T-d) J=z i) ∧
      (Welcome.seen c.x ↔ Weave.Stops (machine payload).compile (false,w)) ∧
      (b=false → Welcome.Arrival c.x (Welcome.arrival T n)) ∧ (b=true → Welcome.quiet c.x) := by
  intro T J b
  exact ⟨(v.speed b m n).trans period,v.whereAt b m n,(v.inside b m n).1,(v.inside b m n).2,
    v.order b m,(v.allowed b).reached,v.source b m n,v.late b m n,v.transferAt b m n,
    (v.alarm b m n).1,(v.alarm b m n).2.2⟩

theorem Batch.distinct : (v.computer false m n).x≠(v.computer true m n).x := by
  intro e
  have t := v.late false m n
  rw [e,v.late true m n] at t;cases t

theorem unbounded (r : Nat) : ∃h,r<index h ∧ Nonempty (Batch h) := by
  obtain ⟨u,t,_⟩ := TrackSync.unbounded r
  exact ⟨u,t,⟨empty u⟩⟩

end Rule30.TrackReturn
