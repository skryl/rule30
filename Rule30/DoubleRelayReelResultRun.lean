import Rule30.DoubleRelayReelResult
import Rule30.DoubleRelayReelHandoffPeriod

/-!
On the same raw-input source compiler, the result contact drives the
three-cell strip. The optional comparison changes only the physical
answer at the indicated absolute time and site, then evolves normally.
-/
namespace Rule30.DoubleRelay.Reel.Handoff.Result
open ForwardLoom.Carousel (date answer layer)
open Recurrent (frame frame_add)
set_option Elab.async false

def board := launch program
def mark (d k : Nat) := date d k+1763
def tick (d k : Nat) := 13*mark d k
def site (d k : Nat) : Int := 7-6*↑(mark d k)
def ready (v : Row) (d : Nat) (j : Int) (k : Nat) :=
  frame (board v d j k) (mark d k)
def arrival (v : Row) (d : Nat) (j : Int) (k : Nat) :=
  send (ready v d j k)
def revised (v : Row) (d : Nat) (j : Int) (k : Nat) (b : Bool) : Row := fun i =>
  if i=site d k then b else run (board v d j k) (tick d k) i

theorem reached (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let i := j+↑k
    Contact (ready v d j k) (layer v d (i-1)) (layer v d i) (layer v d (i+1)) := by
  rw [ready,mark,frame_add]
  exact actual (ingress _ _ _ _ _)

theorem answerAt (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let y := run (board v d j k) (tick d k)
    let p := site d k
    (!y (p-2),!y (p-1),y p)=rawState v d (j+↑k) := by
  have c := (reached v d j k).read
  dsimp only [site,tick]
  rw [show 7-6*(mark d k:Int)-2=5-6*(mark d k:Int) by omega,
      show 7-6*(mark d k:Int)-1=6-6*(mark d k:Int) by omega]
  change (!ready v d j k 5,!ready v d j k 6,ready v d j k 7)=_
  rw [c.1,c.2.1,c.2.2,Bool.not_not,Bool.not_not]
  rfl

theorem joined (v : Row) (d : Nat) (j : Int) (k : Nat) :
    Three.Live (arrival v d j k) (rawState v d (j+↑k)) := (reached v d j k).land

theorem duration (d k : Nat) : tick d k+379=time d k ∧
    6*(mark d k:Int)+177=offset d k := by
  unfold tick mark time offset answer
  omega

theorem sent (x : Row) (i : Int) : send x i=run x 379 (i-177) := by
  change run (frame x 28) 15 (i+(15:Int)-24)=run x (13*28+15) (i-177)
  unfold frame
  rw [Recurrent.translate,run_add]
  congr 1
  omega

theorem position (x : Row) (d k n : Nat) (i : Int) :
    Three.frame (send (fun j => x (j-6*(mark d k:Int)))) n i=
      run x (379+6*n) (i-offset d k-4*n) := by
  have e (y : Row) : send y=fun j => run y 379 (j-177) := funext (sent y)
  rw [Three.frame,visit,e,Recurrent.translate,← run_add,Recurrent.translate]
  have h := (duration d k).2
  congr 1
  omega

theorem readAt (v : Row) (d : Nat) (j : Int) (k n : Nat) (i : Int) :
    Three.frame (arrival v d j k) n i=
      run (board v d j k) (time d k+6*n) (i-offset d k-4*n) := by
  rw [arrival,ready]
  unfold frame
  rw [position,← run_add,← Nat.add_assoc,← (duration d k).1]
  rfl

theorem sweep (v : Row) (d : Nat) (j : Int) (k n : Nat) :
    let y := run (board v d j k) (time d k+6*n)
    let a := offset d k+4*(n:Int)
    (y (8-a),y (9-a),y (10-a))=Three.states (rawState v d (j+↑k)) n := by
  have p := ((joined v d j k).again n).here.read
  rw [Three.read,readAt,readAt,readAt] at p
  simpa only [Int.sub_sub] using p

theorem aligned (v : Row) (d : Nat) (j : Int) (k : Nat) (b : Bool) :
    ForwardLoom.Carousel.set (ready v d j k) b=
      fun i => revised v d j k b (i-6*(mark d k:Int)) := by
  funext i
  simp only [ForwardLoom.Carousel.set,ready,frame,revised,tick,site,
    show i-6*(mark d k:Int)=7-6*(mark d k:Int) ↔ i=7 by omega]

theorem only (v : Row) (d : Nat) (j : Int) (k : Nat) (i : Int) :
    revised v d j k (!(layer v (d+1) (j+↑k))) i ≠ run (board v d j k) (tick d k) i ↔
      i=site d k := by
  have u := congrArg (fun s : Three.State => s.2.2) (answerAt v d j k)
  dsimp only [rawState] at u
  rw [revised,← u]
  by_cases l : i=site d k
  · simp [l]
  · simp [l]

/-- After either value of the physical result, the whole law holds at
every future visit. This is conditioned only on both carried bits being
high, the context where the earlier operand can affect the answer. -/
theorem edited (v : Row) (d : Nat) (j : Int) (k : Nat)
    (g : layer v d (j+↑k)=true) (h : layer v d (j+↑k+1)=true) (b : Bool) (n : Nat) :
    let y := run (revised v d j k b) (379+6*n)
    let a := offset d k+4*(n:Int)
    (y (8-a),y (9-a),y (10-a))=Three.states (true,true,b) n := by
  have p := reached v d j k
  dsimp only at p
  rw [g,h] at p
  have l := p.changed b n
  rw [Three.read,aligned,position,position,position] at l
  simpa only [Int.sub_sub] using l

theorem right (v : Row) (d : Nat) (j : Int) (k : Nat)
    (g : layer v d (j+↑k)=true) (h : layer v d (j+↑k+1)=true) (b : Bool) (n : Nat) :
    run (revised v d j k b) (379+6*n) (10-offset d k-4*n)=b := by
  have p := reached v d j k
  dsimp only at p
  rw [g,h] at p
  have l := p.right b n
  rwa [aligned,position] at l

end Rule30.DoubleRelay.Reel.Handoff.Result
