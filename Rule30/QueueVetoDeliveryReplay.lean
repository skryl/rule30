import Rule30.QueueVetoDeliveryVeto

/-! Physical positions of earlier tests and single-cell diagnostics
on both the incoming pulse and the blocker. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag source active)
open CyclicScan

def meetAt (w : Job) := w.t+flight w.stage.g
def testAt (b : Bool) (n : Nat) (w : Job) := point b n w.atWire (w.stage.j-31)
def lifted (b : Bool) (n : Nat) (w : Job) :=
  Duet.change (run (row b n) (meetAt w)) (point b n (meetAt w) w.stage.l) true

variable (b : Bool) (n : Nat)

theorem collision (w : Job) (i : Int) :
    run (row b n) (meetAt w) (point b n (meetAt w) i)=meeting (ready b n).c w i := by
  rw [physical,meeting,←Ruler.add];rfl

theorem consequence (w : Job) (t : Nat) (i : Int) :
    run (lifted b n w) (wait (kind w.stage.g)+t) (point b n w.atWire i)=
      run (edited (ready b n).c w) t i := by
  let z := switch (meeting (ready b n).c w) w.stage.j (kind w.stage.g)
  let d := shift b n-↑(meetAt w)
  have e : lifted b n w=Copper.place z d := by
    funext r
    have f (j : Int) : run (row b n) (meetAt w) j=meeting (ready b n).c w (d+j) :=
      by rw [←collision,show point b n (meetAt w) (d+j)=j by unfold point d;omega]
    have l : w.stage.j+↑(span (kind w.stage.g))=w.stage.l := by
      rw [Stage.j,mouth,Int.sub_add_cancel];rfl
    unfold lifted Copper.place z switch
    rw [l]
    by_cases p : r=point b n (meetAt w) w.stage.l
    · rw [p,Duet.change.bit,f,
        show d+point b n (meetAt w) w.stage.l=w.stage.l by unfold point d;omega,Duet.change.bit]
    rw [Duet.change.other _ _ _ p,Duet.change.other _ _ _ (by unfold point at p;unfold d;omega),f]
  rw [e,Copper.translate,edited,Copper.Fuse.shifted,frame,←run_add _ t,
    Nat.add_comm t,show d+point b n w.atWire i=i+↑(wait (kind w.stage.g))
      by unfold d point meetAt Job.atWire Stage.endAt duration;omega]

theorem blocked (j : Nat) (l : j≤n) :
    let w := trial false j
    let d := testAt false n w
    (∀t≤72, ¬hit (run (row false n) (w.atWire+t)) d) ∧
    hit (run (lifted false n w) (wait (kind w.stage.g)+72)) d ∧
    Packet.Has (run (lifted false n w) (wait (kind w.stage.g)+72)) (d+1) 16 0xadb := by
  let w := trial false j
  obtain ⟨_,_,p,q,h⟩ := missed j n l
  have e : testAt false n w+1=point false n w.atWire (w.stage.j-31+1) := by
    unfold testAt point;omega
  refine ⟨?_,?_,?_⟩
  · intro t r
    rw [hit,e,testAt,localRun,localRun]
    exact p t r
  · rw [hit,e,testAt,consequence,consequence]
    exact q.1
  intro i u
  rw [show testAt false n w+1+↑i=point false n w.atWire (w.stage.j-31+1+↑i)
      by unfold testAt point;omega,consequence]
  exact h i u

theorem erased (m k : Nat) (v : Word) :
    let w := last b n
    let y := fun i => diagnostic b n w.t (point b n w.t i)
    ¬parse (clock b n) m y k ((!b)::v)=true := by
  have d := (Queue.Binary.reaches (epoch b n) (active b (late n))).2.1
  change (clock b n).E+stamp b (late n)=age (late n) (current b (late n)).tape at d
  rw [(front n b).2,after] at d
  apply Queue.Binary.noHead d
  let w := last b n
  have f : (clock b n).tap (late n+1)=w.stage.r := (wired b n).taps.1
  have u : (clock b n).row (stamp b (late n))=w.stage.plate :=
    (wired b n).row.trans w.actual
  rw [f,u]
  simp only [diagnostic,Nat.lt_irrefl,if_false,Nat.sub_self,run,viewed]
  change Rightmost (Duet.change w.stage.plate w.stage.r true) w.stage.plate w.stage.r
  constructor
  · rw [Duet.change.bit,Bool.xor_true];simp
  intro i h
  exact Duet.change.other _ _ _ (by omega)

end Rule30.QueueVeto.Delivery
