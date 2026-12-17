import Rule30.BobbinPinLaunch

/-! The same single-cell change reverses the actual alarm and reaches the later raw phase-three head. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

theorem ray (a b : Bool) (t : Nat) (l : gate≤t) :
    Rightmost (view (trial a b t) t) (view (run (row a b) t) t) pin := by
  let z := run (row a b) gate
  let q := point gate pin
  have h : Rightmost (CyclicScan.Duet.change z q true) z q := by
    constructor
    · rw [CyclicScan.Duet.change.bit,Bool.xor_true];simp
    exact fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)
  have f := h.after (t-gate)
  unfold z q at f
  rw [←run_add,Nat.add_sub_of_le l,show point gate pin+↑(t-gate)=point t pin by
    unfold point;omega] at f
  rw [trial,QueueVeto.Frontier.Trace.edit,if_neg (by omega)]
  refine ⟨f.1,fun i b => f.2 _ ?_⟩
  unfold point;omega

theorem afterEdit (b : Bool) :
    let t := returnDate b
    Rightmost (view (trial true b t) t) (moving true b 3) pin ∧
      trial true b t (point t pin)=b ∧
      ∀ i v,¬Queue.Binary.parse (clock true b) (Queue.Fast.raw source).length
        (view (trial true b t) t) i (true::v)=true := by
  have r := ray true b (returnDate b) (Nat.le_of_lt (timing b).2.2.1)
  have m : view (run (row true b) (returnDate b)) (returnDate b)=moving true b 3 := by
    rw [moving,(timing b).2.1]
  rw [m] at r
  have z := Bool.eq_not_of_ne r.1
  rw [(returns b).2,Bool.not_not] at z
  refine ⟨r,z,?_⟩
  have g := date _ _ (threeLive b)
  rw [(firstBirth b).2] at g
  intro i v
  apply Queue.Binary.noHead (c:=clock true b) (n:=elapsed true b 3) (j:=3)
    (v:=false::false::false::false::(if b then Y else [])) (head:=true) g
  rw [←seen,show 3+1=4 by decide,tapped]
  exact r

theorem isolated (a b : Bool) (z : Nat → Row)
    (h : ∀ t,t<gate → z t=run (row a b) t)
    (k : ∀ t,z (gate+t)=run (z gate) t)
    (w : ∀ j<point gate pin,z gate j=run (row a b) gate j) :
    Reports z (z gate (point gate pin)) := by
  have r : ∀ j<pin,view (z gate) gate j=ready a b j := by
    intro j l
    rw [ready,←physical,view,view,w _ (by unfold point;omega)]
  refine signal (fun t l => ?_) k ?_ rfl
  · rw [Fires,h t l];exact prior _ _ t l
  obtain ⟨g,_⟩ := assembled a b
  refine ⟨⟨fun i l => ?_⟩,?_⟩
  · rw [r _ (by unfold pin level at *;omega),g.loaded.lower _ l]
  rw [r _ (by decide : level<pin),g.zero]

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
