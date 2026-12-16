import Rule30.CopperAnthemClock

/-! A common date lies inside the very same generated command on all four inputs. The physical sender uses the third bit alone. The equivalence with the three physical highs is restricted to these inputs and this chosen command. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

variable (h n : Nat) (x y : Bool)
def begin := before h+248+40*turns n

theorem place : begin h n+20=K h n := by unfold begin turns K;omega

theorem threeBits {i : Nat} (e : i+20≤K h n) :
    Triple (root h x y) i ↔
      bit h n x y i=true ∧ bit h n x y (i+10)=true ∧ bit h n x y (i+20)=true := by
  have q (j : Nat) (l : j≤K h n) : High (root h x y) j ↔ bit h n x y j=true := by
    change (now h x y j).tape.head?=some true ↔ _
    rw [rawHead h n x y l,Option.some.injEq]
  rw [Triple,q i (by omega),q (i+10) (by omega),q (i+20) e]

theorem selected :
    Triple (root h x y) (begin h n) ↔ nand x y=true :=
  ⟨fun p => (outcome h x y).mp ⟨_,p⟩,fun g => (triple h x y g (40*turns n)).mpr (by omega)⟩

theorem missed (g : nand x y=true) (m : Nat) (e : m<turns n) :
    let i := before h+248+40*m
    let b := bit h n x y
    b i=true ∧ b (i+10)=true ∧ b (i+20)=true ∧
    launch h n x y (i+20)<(rig h n).tick ∧
    ∀t≤launch h n x y (i+20),¬Watched.alarm.fires (run (row h n x y) t) := by
  have l : before h+248+40*m+20<K h n := by unfold turns at e;unfold K;omega
  have r := (threeBits h n x y (Nat.le_of_lt l)).mp ((triple h x y g _).mpr (by omega))
  have f : launch h n x y (before h+248+40*m+20)<(rig h n).tick :=
    Nat.lt_trans (Quartet.strict (rig h n) _ _ (odd h n) l (liveAll h x y _)) (inside h n x y).1
  refine ⟨r.1,r.2.1,r.2.2,f,?_⟩
  intro t b
  exact (first h n x y g).2 _ (by unfold Chant.due;omega)

theorem simultaneous :
    let q := rig h n
    let u := row h n x y
    let t := launch h n x y (K h n)
    let j := site h n x y
    t<q.tick ∧ q.tick<launch h n x y (K h n+1) ∧
    (now h x y (K h n)).tape.head?=some (nand x y) ∧
    run u t (j+↑t)=nand x y ∧ j+↑q.tick=Chant.port q ∧
    run u q.tick (Chant.port q)=nand x y ∧
    run (changed h n x y) (q.tick-t) (Chant.port q)=(!nand x y) ∧
    (Watched.alarm.eventually (reset h n x y) ↔ nand x y=false) :=
  ⟨(inside h n x y).1,(inside h n x y).2,signal h n x y,
    (headSite h n x y).1,(headSite h n x y).2,contact h n x y,
    carries h n x y (Nat.le_of_lt (inside h n x y).1),switched h n x y⟩

theorem localTest :
    let b := bit h n x y
    let i := begin h n
    Repetition.Failed (run (row h n x y)) 0 ↔
      b i=true ∧ b (i+10)=true ∧ b (i+20)=true :=
  (heartbeat h n x y).trans ((selected h n x y).symm.trans (threeBits h n x y (Nat.le_of_eq (place h n))))

theorem report (e : nand x y=true) :
    let t := launch h n x y
    let d := Chant.due (rig h n)
    let a := row h n x y
    Watched.Control.First a d ∧ Repetition.Broken (run a) 0 (d+1) ∧
    t (K h n+14)<d ∧ d<t (K h n+15) :=
  ⟨first _ _ _ _ e,firstMiss _ _ _ _ e,ringing _ _ _ _ e⟩

theorem intact :
    let t := launch h n true true
    let a := row h n true true
    let d := Chant.due (rig h n)
    (∀j,¬Watched.alarm.fires (run a j)) ∧ (∀j,run a (j+13) 0=run a j 0) ∧
    t (K h n+1)<d ∧ d<t (K h n+2) :=
  ⟨never _ _ _ _ rfl,unbroken _ _ _ _ rfl,listening _ _ _ _ rfl⟩

end Rule30.Copper.Anthem
