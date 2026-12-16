import Rule30.CopperChantQuiet

/-! All earlier complete triples are literal, and all are missed by the receiver. The same one-cell change also rejects every high parse of the original moving reader. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat)

theorem rawHigh (i : Nat) (h : i≤K n) :
    raw (rig P n) seedTape i=true ↔
      i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  rw [←Track.Latch.high_iff P i]
  have w := literal (rig P n) seedTape h (liveAll P n true _)
  change (iterateSource CTS.next (Track.Latch.seed P) i).tape.head?=some _ at w
  rw [Track.High,w,Option.some.injEq]

theorem missed (m : Nat) (h : m≤n) :
    let q := rig P n
    raw q seedTape (40*m)=true ∧ raw q seedTape (40*m+10)=true ∧
    raw q seedTape (40*m+20)=true ∧ q.time seedTape (40*m+20)<q.tick ∧
    ∀t≤q.time seedTape (40*m+20),¬Watched.alarm.fires (run (row P n true) t) := by
  have g : 40*m+20<K n := by unfold K wait;omega
  have a : (rig P n).time seedTape (40*m+20)<(rig P n).tick := by
    rw [←begins]
    exact (rig P n).earlier _ (liveAll P n true _) g
  refine ⟨(rawHigh _ _ _ (by omega)).mpr (by omega),
    (rawHigh _ _ _ (by omega)).mpr (by omega),
    (rawHigh _ _ _ (by omega)).mpr (by omega),a,?_⟩
  intro t l
  exact (heard P n).2 _ (by unfold due;omega)

theorem reject {q : Socket} {u v : Word} (h : q.Meets u true)
    (f : Copper.flip (run (board q u) q.tick) (port q)=run (board q v) q.tick)
    (i : Nat) (w : Word) :
    ¬parse (reader q u) q.width (fun j => run (board q v) q.tick (j-base q+↑q.tick)) i (true::w)=true := by
  obtain ⟨_,r,_,a⟩ := h
  have z : (reader q u).E+q.elapsed=age q.command (true::r) := a
  refine Queue.Binary.noHead z ?_ i w
  have m : (reader q u).tap (q.command+1)-base q+↑q.tick=port q := by
    rw [tap _ _ (Nat.le_refl _)]
    have l := pos q
    unfold stationAt Socket.ray at *
    omega
  have e (j : Int) :
      (reader q u).row q.elapsed j=run (board q u) q.tick (j-base q+↑q.tick) :=
    (physical q u _ j).symm
  constructor
  · dsimp only
    rw [e,m,←f,Copper.flip,if_pos rfl]
    intro g;exact (Bool.not_eq_self _).mp g
  intro j l
  dsimp only
  rw [e,←f,Copper.flip,if_neg (by omega)]

theorem veto (i : Nat) (w : Word) :
    let q := rig P n
    let y : Row := fun j => run (row P n false) q.tick (j-base q+↑q.tick)
    ¬parse (reader q seedTape) q.width y i (true::w)=true :=
  reject (v:=extra n) (meets P n) (switch P n) i w

end Rule30.Copper.Chant
