import Rule30.CopperQuartetBoard

/-! Separate one-bit diagnostics at the authentic launch and at the plate. The launch diagnostic need not preserve the receiver downstream. -/
namespace Rule30.Copper.Quartet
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
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (h n z : Nat) (x y : Bool)
def c := reader (rig h n z) (rate h n) (tape h x y) (odd h n)
def site := (c h n z x y).tap (K h n+1)-Chant.base (rig h n z)
def changed :=
  let t := launch h n z x y (K h n)
  Copper.flip (run (row h n z x y) t) (site h n z x y+↑t)
def reset :=
  let q := rig h n z
  Copper.flip (run (row h n z x y) q.tick) (Chant.port q)

theorem carries (a : launch h n z x y (K h n)≤(rig h n z).tick) :
    let q := rig h n z
    let t := launch h n z x y (K h n)
    run (changed h n z x y) (q.tick-t) (Chant.port q)=(!nor x y) := by
  have m : site h n z x y+↑(rig h n z).tick=Chant.port (rig h n z) :=
    (headSite h n z x y).2
  apply Eq.trans _ (congrArg Bool.not (contact h n z x y))
  apply Unison.transport _ _ _ _ _ a
  omega

theorem rejected (i : Nat) (w : Word) :
    let q := rig h n z
    let t := launch h n z x y (K h n)
    let u : Row := fun j => changed h n z x y (j-Chant.base q+↑t)
    ¬parse (c h n z x y) q.width u i (nor x y::w)=true := by
  let q := rig h n z
  let t := launch h n z x y (K h n)
  have g : live q.prog (tape h x y) (K h n) := liveAll h x y _
  obtain ⟨v,d⟩ : ∃v,(now h x y (K h n)).tape=nor x y::v := by
    have f := signal h n x y
    cases a : (now h x y (K h n)).tape with
    | nil => rw [a] at f;contradiction
    | cons b u =>
      rw [a,List.head?_cons] at f
      exact ⟨u,congrArg (fun b => b::u) (Option.some.inj f)⟩
  have a : (c h n z x y).E+q.strobe (tape h x y) (K h n)=age (K h n) (nor x y::v) := by
    rw [←d]
    exact (Queue.Binary.reaches (c:=c h n z x y) rfl g).2.1
  refine Queue.Binary.noHead a ?_ i w
  have e (j : Int) :
      (c h n z x y).row (q.strobe (tape h x y) (K h n)) j=
        run (row h n z x y) t (j-Chant.base q+↑t) :=
    (Chant.physical q _ _ j).symm
  change Rightmost (fun j => changed h n z x y (j-Chant.base q+↑t)) _
    ((c h n z x y).tap (K h n+1))
  have f : changed h n z x y=Copper.flip (run (row h n z x y) t)
      ((c h n z x y).tap (K h n+1)-Chant.base q+↑t) := rfl
  constructor
  · dsimp only
    rw [f,e,Copper.flip,if_pos rfl]
    exact fun a => (Bool.not_eq_self _).mp a
  intro j l
  dsimp only
  rw [f,e,Copper.flip,if_neg (by omega)]

theorem reversed : Watched.alarm.eventually (reset h n z x y) ↔ nor x y=false :=
  (Unison.receiver (rig h n z) (adapter (rig h n z) (rate h n) (tape h x y))).trans
    (iff_of_eq (congrArg (fun b => b=false) (contact h n z x y)))

end Rule30.Copper.Quartet
