import Rule30.DoubleRelayBobbinTrackOriginLatch
import Rule30.DoubleRelayBobbinTrackMirror

/-! A stationary checksum distinguishes the genuine and spurious 40-command terminal arrivals in Mirror. Unbounded trace processing and candidate interval endpoints remain external. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

open Mirror (Twin tape report)
open Latch.Script (program)

variable {k M a b D : Nat} (e : Twin k M a b D)
include e

theorem copied {n s : Nat} (f : report a b n s) :
    Appears program (tape a b) singleton n s ∧
    Appears program (tape b a) singleton n (D+s) ∧
    ∀m,¬Mirror.opening b a m (D+s) := by
  have x := (current (p:=program) (w:=tape a b) f rfl).1
  refine ⟨x,appears_iff.mpr ?_,(e.transfer f).2⟩
  exact (e.same s).2.trans (appears_iff.mp x)

/-- Record the stationary pair from a true marker and its translated
counterfeit. The samples are synchronous relative to those two starts.
Before one seventh of the next interval elapses, some sample disagrees. -/
theorem distinguish {n s t : Nat} (f : report a b n s) (g : report a b (n+40) t) :
    s<t ∧
      ∃i<span s t,record (run (ready program (tape a b)) s) i≠
        record (run (ready program (tape b a)) (D+s)) i := by
  obtain ⟨x,y,_⟩ := copied e f
  obtain ⟨u,v,_⟩ := copied e g
  have j := ordered x u (by omega)
  have z := (room y v (by omega)).2
  have p := e.delay
  have h : D+s≤span s t-1 := by unfold span;omega
  obtain ⟨i,l,r⟩ := clash (p:=program) (u:=tape a b) (v:=tape b a) (s:=s) (t:=D+s)
    (by omega) h (by omega)
  exact ⟨j,i,by omega,r⟩

theorem identified {n s t : Nat} (f : report a b n s) (g : report a b (n+40) t)
    (l : (tape a b).length≤n) :
    let m := span s t
    let q := sample program (tape b a) (D+s) m
    let r := sample program (tape a b) s m
    rankOf program q=n ∧ rankOf program r=n ∧
    priorOf program q=tape b a ∧ priorOf program r=tape a b ∧ q≠r := by
  obtain ⟨x,y,_⟩ := copied e f
  obtain ⟨u,v,_⟩ := copied e g
  have c := listen x u (by omega) l
  have d := listen y v (by omega) (by rw [e.equal];exact l)
  rw [show span (D+s) (D+t)=span s t by unfold span;omega] at d
  exact ⟨d.1,c.1,d.2,c.2,fun h => Mirror.different e.ordered
    (d.2.symm.trans ((congrArg (priorOf program) h).trans c.2))⟩

/-- All the spurious nine-probe reports still succeed in moving
coordinates. The same algorithm on the fixed stations gives the true
input of each board, including the nonhalting one. -/
theorem separation :
    ∃j,∀i,∃s t,s<t ∧ report a b (j+40*i) s ∧ report a b (j+40*i+40) t ∧
      Mirror.nine (Mirror.board b a) (j+40*i) (D+s) ∧
      (∀m,¬Mirror.opening b a m (D+s)) ∧
      priorOf program (sample program (tape a b) s (span s t))=tape a b ∧
      priorOf program (sample program (tape b a) (D+s) (span s t))=tape b a ∧
      ∃u<span s t,record (run (ready program (tape a b)) s) u≠
        record (run (ready program (tape b a)) (D+s)) u := by
  obtain ⟨j,h⟩ := (Mirror.accepts a b).mpr (Nat.le_of_lt e.ordered)
  obtain ⟨r,z⟩ := h 0
  have l := (current (p:=program) (w:=tape a b) z rfl).2
  refine ⟨j+40,fun i => ?_⟩
  obtain ⟨s,f⟩ := h (i+1)
  obtain ⟨t,g⟩ := h (i+2)
  rw [show j+40*(i+1)=j+40+40*i by omega] at f
  rw [show j+40*(i+2)=j+40+40*i+40 by omega] at g
  have d := e.transfer f
  have x := distinguish e f g
  have c := identified e f g (by omega)
  exact ⟨s,t,x.1,f,g,d.1,d.2,c.2.2.2.1,c.2.2.1,x.2⟩

end Rule30.DoubleRelay.Bobbin.Track.Origin
