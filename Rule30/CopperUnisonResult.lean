import Rule30.CopperUnisonReceiver

/-! Both productive orbits occupy the same generated command at an arbitrarily late stationary decision. Its date is calibrated before installation. This is a restricted two-tape family. -/
namespace Rule30.Copper.Unison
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
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat)
def code := Chant.encoding (rig P n)
theorem mounted (b : Bool) : (code P n).row (tape b)=row P n b :=
  Chant.installed _ _

theorem ongoing (b : Bool) (j : Nat) :
    let q := rig P n
    let c := Chant.reader q (tape b)
    let x := Chant.moving q (tape b) j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(now P b j).tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape (program P)) x v ↔ v=t) ∧
        q.time (tape b) j+q.period*t=q.time (tape b) (j+1) :=
  Chant.simulation (rig P n) (tape b) j (liveAll P b _)

theorem rawHigh (i : Nat) (h : i≤K n) (e : High (root P true) i) :
    Chant.raw (rig P n) (tape true) i=true := by
  have w := Chant.literal (rig P n) (tape true) h (liveAll P true _)
  exact Option.some.inj (w.symm.trans e)

theorem missed (m : Nat) (e : m<turns n) :
    let q := rig P n
    let i := 16+40*m
    let r := Chant.raw q (tape true)
    r i=true ∧ r (i+10)=true ∧ r (i+20)=true ∧
    q.time (tape true) (i+20)<q.tick ∧
    ∀t≤q.time (tape true) (i+20),¬Watched.alarm.fires (run (row P n true) t) := by
  have g : 16+40*m+20<K n := by unfold turns at e;unfold K;omega
  have h := (signature P (40*m)).mpr (by omega)
  have a := Nat.lt_of_lt_of_le ((rig P n).earlier (tape true) (liveAll P true _) g)
    (inside P n true).1
  refine ⟨rawHigh _ _ _ (by omega) h.1,rawHigh _ _ _ (by omega) h.2.1,
    rawHigh _ _ _ (by omega) h.2.2,a,?_⟩
  intro t l
  exact (heard P n).2 _ (by unfold Chant.due;omega)

theorem simultaneous (b : Bool) :
    let q := rig P n
    let x := row P n b
    let c := Chant.reader q (tape b)
    let k := K n
    let t := q.time (tape b) k
    t≤q.tick ∧ q.tick<q.time (tape b) (k+1) ∧
    (now P b k).tape.head?=some b ∧
    run x t (c.tap (k+1)-Chant.base q+↑t)=b ∧
    c.tap (k+1)-Chant.base q+↑q.tick=Chant.port q ∧
    run x q.tick (Chant.port q)=b ∧
    run (changeBit q (tape b)) (q.tick-t) (Chant.port q)=(!b) ∧
    (Watched.alarm.eventually (reset q (tape b)) ↔ b=false) := by
  have h : (now P b (K n)).tape.head?=some b := by
    rw [liveBit];cases b <;> rfl
  have m (q : Socket) : (Chant.reader q (tape b)).tap (q.command+1)-
      Chant.base q+↑q.tick=Chant.port q := by
    rw [Chant.tap _ _ (Nat.le_refl _)]
    exact atPort q
  exact ⟨(inside P n b).1,(inside P n b).2,h,atStart P n b,m (rig P n),
    contact P n b,critical P n b,flipped P n b⟩

theorem decision (b : Bool) :
    Watched.alarm.eventually ((code P n).row (tape b)) ↔ ∃j,Triple (root P b) j := by
  rw [mounted,criterion,existsTriple]

theorem repetition (b : Bool) :
    Watched.alarm.eventually ((code P n).row (tape b)) ↔
      ∃k,∀i,Triple (root P b) (k+i) ↔ i%40=0 := by
  rw [mounted,criterion,recurring]

theorem timing :
    let q := rig P n
    Watched.Control.First (row P n true) (Chant.due q) ∧
      q.time (tape true) (K n+10)<Chant.due q ∧
      Chant.due q<q.time (tape true) (K n+11) ∧
      (∀t,¬Watched.alarm.fires (run (row P n false) t)) ∧
      ∀t≤q.tick+1,∀i≤41,run (row P n false) t i=run (row P n true) t i :=
  ⟨heard P n,(window P n).1,(window P n).2,never P n,
    fun _ h _ l => Chant.prior (rig P n) (tape false) (tape true) h l⟩

end Rule30.Copper.Unison
