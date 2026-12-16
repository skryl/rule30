import Rule30.DoubleRelayBobbinTrackPostRailPhase
import Rule30.DoubleRelayBobbinTrackLatchEdgeScript

/-! The terminal orbit gives a cofinal sequence of highs for
which every unbroken 0110 trajectory ends far to the east.
Suppressing such a high changes the task of the phase receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Rail
open HiddenTile.Ivy.Fifo (Word)
open Latch (Emitter seed initial)
open Latch.Duo (samples Tuned pos)
open Latch.Duo.East (gate row tick)
open Latch.Duo.East.Blank (launch anchor)
set_option Elab.async false
set_option maxHeartbeats 750000

variable {P v : Word} {i : Nat} {H : Prop}

theorem second (t : Tuned P) (h : Emitter P v H)
    (s : iterateSource CTS.next (Latch.initial P v) i=seed P) :
    samples P v true (pos P v (i+10))=true ∧ tick P v (pos P v (i+10))%7=2 := by
  have f : i%8=0 := by rw [←Latch.Clock.phase h i,s];rfl
  have fire (k : Nat) : High (Latch.initial P v) (i+k) ↔
      k%40=0 ∨ k%40=10 ∨ k%40=20 ∨ k%40=34 := by
    rw [High,Code.plus,s,←Latch.high_iff P];rfl
  have w : Latch.Bell.Adj (Latch.initial P v) (i+10) (i+20) := by
    refine ⟨(fire 10).mpr (by decide),(fire 20).mpr (by decide),by omega,?_⟩
    intro k l r
    rw [show k=i+(k-i) by omega,fire];omega
  have u := Latch.Duo.jump t h w
  rw [Latch.Duo.six h s,show (i+10)%8=2 by omega,show i+20-(i+10)=10 by omega,
    show Latch.Duo.tone 2 10=2 by decide] at u
  refine ⟨(Latch.Duo.sample_at h true _).trans ((Latch.Duo.source ..).mpr w.1),?_⟩
  have y := Latch.Duo.date t h true 0 (pos P v (i+10))
  change (0+tick P v (pos P v (i+10)))%7=(0+5+1*_)%7 at y
  omega

theorem cofinal (t : Tuned P) (h : Emitter P v H) (yes : H) (cut : Nat) :
    ∃j≥cut,samples P v true j=true ∧ tick P v j%7=2 := by
  obtain ⟨i,s⟩ := h.stable yes
  refine ⟨pos P v (i+40*cut+10),?_,second t h (s cut).1⟩
  have f := Latch.Duo.bound P v (i+40*cut+10)
  unfold pos;omega

def Sends (P v : Word) (i : Nat) (X : Int) :=
  ∃d n j,Packet (run (row P v) (launch P v i d n)) (anchor P v i d n) j ∧
    anchor P v i d n-↑j=X

theorem narrow (t : Tuned P) (h : Emitter P v H) (hi : samples P v true i=true)
    {X : Int} (p : Sends P v i X) : 3070≤X := by
  obtain ⟨d,n,j,z,rfl⟩ := p
  exact sharpen h t d n j hi (clearance (packet z))

theorem missed (t : Tuned P) (h : Emitter P v H) (yes : H) (cut : Nat) (X : Int) :
    ∃j≥cut,samples P v true j=true ∧ ∀x≤X,¬Sends P v j x := by
  obtain ⟨j,l,hi,b⟩ := cofinal t h yes (cut+X.natAbs)
  refine ⟨j,by omega,hi,?_⟩
  rintro x u ⟨d,n,k,z,rfl⟩
  have y := (distant t h hi b d n k (clearance (packet z))).2
  have e := Latch.Duo.East.radius P v j
  omega

theorem script {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (yes : Halts (Two.step q) (Two.stopped q) s) (cut : Nat) (X : Int) :
    let P := Latch.Edge.Script.P
    let v := Latch.Edge.Script.word q s
    ∃j≥cut,samples P v true j=true ∧ ∀x≤X,¬Sends P v j x :=
  missed Latch.Edge.Script.tuned (Latch.Edge.Script.certificate q s).1 yes cut X

end Rule30.DoubleRelay.Bobbin.Track.Post.Rail
