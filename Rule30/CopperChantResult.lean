import Rule30.CopperChantTrials

/-! For every payload P and any number of skipped triples a genuine middle high drives a fixed two-cell detector. The preparation selects a cycle in advance. -/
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

def install (s : Word → Socket) (f : Word → Word) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start v := floor (s v)+1
  data v := patch (s v) (f v)

theorem unwrap (s : Word → Socket) (f : Word → Word) (v : Word) :
    (install s f).row v=(encoding (s v)).row (f v) := by
  funext i
  simp only [Encoding.row,install,encoding]

def code := install (fun v => rig P v.tail.length) (fun v => tape v.tail.length (v.headD false))

def request (b : Bool) := b::List.replicate n false

theorem mounted (b : Bool) : (code P).row (request n b)=row P n b := by
  rw [code,unwrap,show (request n b).tail.length=n by rw [request,List.tail_cons,List.length_replicate],
    show (request n b).headD false=b from rfl]
  exact installed (rig P n) (tape n b)

theorem ongoing (b : Bool) (j : Nat) :
    let q := rig P n
    let u := tape n b
    let c := reader q u
    let x := moving q u j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(current P n b j).tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape (program P)) x v ↔ v=t) ∧
        q.time u j+q.period*t=q.time u (j+1) :=
  simulation (rig P n) (tape n b) _ (liveAll P n b _)

theorem middle :
    let q := rig P n
    let x := row P n true
    let y := row P n false
    (reader q seedTape).tap (K n+1)-base q+↑q.tick=port q ∧
    q.time seedTape (K n)=q.tick ∧
    run x q.tick (port q)=true ∧
    Copper.flip (run x q.tick) (port q)=run y q.tick ∧
    q.tick<q.time (extra n) 1 ∧
    Watched.Control.First x (due q) ∧
    q.time seedTape (K n+10)<due q ∧ due q<q.time seedTape (K n+11) ∧
    (∀t,¬Watched.alarm.fires (run y t)) ∧
    (∀t≤q.tick+1,∀i≤41,run x t i=run y t i) := by
  have e : atSite (rig P n) seedTape (K n)=port (rig P n) := site _ _ (begins P n)
  rw [atSite,begins P n] at e
  exact ⟨e,begins P n,selected P n,switch P n,busy P n,heard P n,
    (window P n).1,(window P n).2,never P n,
    fun _ h _ l => prior (rig P n) seedTape (extra n) h l⟩

theorem result (b : Bool) :
    Watched.alarm.eventually ((code P).row (request n b)) ↔
      ∃j,Track.Triple (root P n b) j := by
  rw [mounted,criterion]

end Rule30.Copper.Chant
