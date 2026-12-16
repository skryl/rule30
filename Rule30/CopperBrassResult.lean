import Rule30.CopperBrassReplay

/-! With a finite preloaded prefix, the compiled interpreter continues forever. All station reports are sound without an observer timeout. Completeness is existential across prefixes, with no computable adequate bound asserted. -/
namespace Rule30.Copper.Brass
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def receiver (P v : Word) (k : Nat) :=
  (installation (wireBits P v) k (table P)).row (Weave.input v)

def device (P v : Word) (k : Nat) :=
  Alto.carrier _ (Weave.input v) (Meter.latchWide P) (rail (wireBits P v) k)

theorem one_run (P v : Word) (k : Nat) : receiver P v k=(device P v k).row :=
  installed _ _ _ _

theorem execution (h : Emitter P v H) (k i : Nat) :
    let p := table P
    let w := Weave.input v
    let c := device P v k
    let y := Ruler.frame (receiver P v k) (whenAt c p w i)
    (∀j v,c.clock.parse y j v=true ↔ j=3*i ∧ v=line p w i) ∧
    (∃d,0<d ∧ (∀n,c.clock.Move p.size (Queue.data p).length y n ↔ n=d) ∧
      whenAt c p w (i+1)=whenAt c p w i+c.period*d) ∧
    whenAt c p w i<direct c p w i ∧ direct c p w i≤Solo.contact P v i ∧
    (readout c p w i=true ↔ High (initial P v) i) := by
  rw [one_run]
  exact live_word h (rail (wireBits P v) k) i

theorem precise (g : Checks P v H) (k i : Nat) :
    report (receiver P v k) i ↔ i<k ∧ ∃j,Slot P v true (40*j+20) ∧
      524288*i=524287+Solo.contact P v (40*(j+1)) := by
  rw [receiver,exact,←g.exact]
  rfl

theorem safe (g : Checks P v H) (k i : Nat) (q : report (receiver P v k) i) : H :=
  g.detector.mp ⟨i,(exact _ _ _ _ _).mp q |>.2⟩

theorem complete (g : Checks P v H) :
    (∃k,∃i,report (receiver P v k) i) ↔ H := by
  constructor
  · rintro ⟨k,i,h⟩
    exact safe g k i h
  intro h
  obtain ⟨i,r⟩ := g.detector.mpr h
  exact ⟨i+1,i,(exact (table P) (Weave.input v) (wireBits P v) _ _).mpr ⟨Nat.lt_succ_self _,r⟩⟩

theorem all_late (g : Checks P v H) (h : H) :
    ∃n,∀j,n≤j → ∃i,524288*i=524287+Solo.contact P v (40*j) ∧
      ∀k,report (receiver P v k) i ↔ i<k := by
  obtain ⟨n,e⟩ := g.every h
  refine ⟨n,fun j l => ?_⟩
  obtain ⟨i,r,b⟩ := e j l
  refine ⟨i,b,fun k => ?_⟩
  rw [receiver,exact]
  exact and_iff_left r

theorem script {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    (∃k,∃i,report (receiver Track.Latch.Script.P (Track.Latch.Script.word p s) k) i) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  complete (Alto.script p s)

end Rule30.Copper.Brass
