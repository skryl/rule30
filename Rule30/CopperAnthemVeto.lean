import Rule30.CopperAnthemBoard

/-! The genuine command bit controls the later plate bit on each branch. The launch and plate interventions here are distinct diagnostic experiments. -/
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
def c := Quartet.reader (rig h n) (rate h n) (tape h x y) (odd h n)
def site := (c h n x y).tap (K h n+1)-Chant.base (rig h n)
def changed :=
  let t := launch h n x y (K h n)
  Copper.flip (run (row h n x y) t) (site h n x y+↑t)
def reset :=
  let q := rig h n
  Copper.flip (run (row h n x y) q.tick) (Chant.port q)

theorem carries (a : launch h n x y (K h n)≤(rig h n).tick) :
    let q := rig h n
    let t := launch h n x y (K h n)
    run (changed h n x y) (q.tick-t) (Chant.port q)=(!nand x y) := by
  have m : site h n x y+↑(rig h n).tick=Chant.port (rig h n) :=
    (headSite h n x y).2
  apply Eq.trans _ (congrArg Bool.not (contact h n x y))
  apply Unison.transport _ _ _ _ _ a
  omega

theorem rejected (i : Nat) (w : Word) :
    let q := rig h n
    let t := launch h n x y (K h n)
    let u : Row := fun j => changed h n x y (j-Chant.base q+↑t)
    ¬parse (c h n x y) q.width u i (nand x y::w)=true := by
  let q := rig h n
  let t := launch h n x y (K h n)
  have g : live q.prog (tape h x y) (K h n) := liveAll h x y _
  obtain ⟨v,d⟩ : ∃v,(now h x y (K h n)).tape=nand x y::v := by
    have f := signal h n x y
    cases a : (now h x y (K h n)).tape with
    | nil => rw [a] at f;contradiction
    | cons b u =>
      rw [a,List.head?_cons] at f
      exact ⟨u,congrArg (fun b => b::u) (Option.some.inj f)⟩
  have a : (c h n x y).E+q.strobe (tape h x y) (K h n)=age (K h n) (nand x y::v) := by
    rw [←d]
    exact (Queue.Binary.reaches (c:=c h n x y) rfl g).2.1
  refine Queue.Binary.noHead a ?_ i w
  have e (j : Int) :
      (c h n x y).row (q.strobe (tape h x y) (K h n)) j=
        run (row h n x y) t (j-Chant.base q+↑t) :=
    (Chant.physical q _ _ j).symm
  change Rightmost (fun j => changed h n x y (j-Chant.base q+↑t)) _
    ((c h n x y).tap (K h n+1))
  have f : changed h n x y=Copper.flip (run (row h n x y) t)
      ((c h n x y).tap (K h n+1)-Chant.base q+↑t) := rfl
  constructor
  · dsimp only
    rw [f,e,Copper.flip,if_pos rfl]
    exact fun a => (Bool.not_eq_self _).mp a
  intro j l
  dsimp only
  rw [f,e,Copper.flip,if_neg (by omega)]

theorem switched : Watched.alarm.eventually (reset h n x y) ↔ nand x y=false :=
  (Unison.receiver (rig h n) (adapter (rig h n) (rate h n) (tape h x y))).trans
    (iff_of_eq (congrArg (fun b => b=false) (contact h n x y)))

end Rule30.Copper.Anthem
