import Rule30.CopperQuartetTime

/-! Two width-only reserves. The early plate catches a real recurring middle high. The delayed plate samples after the corresponding moving command launches on all four branches. Neither installation can listen indefinitely. -/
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

variable (h n : Nat)

def turns := 18+21*n

theorem skipped (z : Nat)
    (a : launch h n z false false (K h n)≤(rig h n z).tick)
    (m : Nat) (e : m<turns n) :
    let i := before h+440+40*m
    let b := bit h n z false false
    b i=true ∧ b (i+10)=true ∧ b (i+20)=true ∧
    launch h n z false false (i+20)<(rig h n z).tick ∧
    ∀t≤launch h n z false false (i+20),¬Watched.alarm.fires (run (row h n z false false) t) := by
  have l : before h+440+40*m+20<K h n := by unfold turns at e;unfold K;omega
  have g := (triple h (40*m)).mpr (by omega)
  have d (j : Nat) (u : j≤K h n) (r : High (root h false false) j) :
      bit h n z false false j=true :=
    Option.some.inj ((rawHead h n z false false u).symm.trans r)
  have f : launch h n z false false (before h+440+40*m+20)<(rig h n z).tick :=
    Nat.lt_of_lt_of_le (strict (rig h n z) _ _ (odd h n) l (liveAll h false false _)) a
  refine ⟨d _ (by omega) g.1,d _ (by omega) g.2.1,d _ (by omega) g.2.2,f,?_⟩
  intro t b
  exact (first h n z false false rfl).2 _ (by unfold Chant.due;omega)

theorem during :
    let z := early h n
    let q := rig h n z
    let t := launch h n z false false
    let a := row h n z false false
    let j := before h+440+40*turns n
    Triple (root h false false) j ∧ j+10=K h n ∧
    t (K h n)<q.tick ∧ q.tick<t (K h n+1) ∧
    bit h n z false false (K h n)=true ∧
    run a q.tick (Chant.port q)=true ∧
    run (changed h n z false false) (q.tick-t (K h n)) (Chant.port q)=false ∧
    ¬Watched.alarm.eventually (reset h n z false false) ∧
    Watched.Control.First a (Chant.due q) ∧
    t (K h n+10)<Chant.due q ∧ Chant.due q<t (K h n+11) := by
  have b := inside h n
  exact ⟨(triple h _).mpr (by omega),by dsimp only [K,turns];omega,
    b.1,b.2.1,selectedHead _ _ _ _ _,contact _ _ _ _ _,
    carries _ _ _ _ _ (Nat.le_of_lt b.1),
    fun e => (show true≠false from by decide) ((reversed h n (early h n) false false).mp e),first _ _ _ _ _ rfl,b.2.2⟩

theorem delayed (x y : Bool) :
    let z := late h n
    let q := rig h n z
    let t := launch h n z x y (K h n)
    let a := row h n z x y
    t<q.tick ∧ bit h n z x y (K h n)=nor x y ∧
    run a q.tick (Chant.port q)=nor x y ∧
    run (changed h n z x y) (q.tick-t) (Chant.port q)=(!nor x y) ∧
    (Watched.alarm.eventually (reset h n z x y) ↔ nor x y=false) ∧
    (Watched.alarm.eventually a ↔ ∃j,∀i,Triple (root h x y) (j+i) ↔ i%40=0) := by
  have b := after h n x y
  exact ⟨b,selectedHead _ _ _ _ _,contact _ _ _ _ _,carries _ _ _ _ _ (Nat.le_of_lt b),
    reversed _ _ _ _ _,(criterion _ _ _ _ _).trans (recurring h x y).symm⟩

theorem verdict (z : Nat) :
    Watched.Control.First (row h n z false false) (Chant.due (rig h n z)) ∧
    ∀x y : Bool,x=true ∨ y=true → ∀t,¬Watched.alarm.fires (run (row h n z x y) t) := by
  refine ⟨first h n z false false rfl,?_⟩
  intro x y g
  apply never
  rcases g with rfl|rfl <;> simp [nor]

end Rule30.Copper.Quartet
