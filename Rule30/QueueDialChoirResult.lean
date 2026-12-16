import Rule30.QueueDialChoirTwin

/-! A single exact generated-head launch both controls the later active tap reading and vetoes the entire stationary report. No clock choice enters the passive detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


variable (u : Pairs)

theorem synchronized (t : Nat) :
    visit u t (Weft.index u)=delay u+t ↔ Lace.Mark.Stops u := by
  rw [←Weft.equivalent]
  constructor
  · intro a
    cases h : sameBits u
    · exact False.elim (Nat.ne_of_lt (earlier u h t) a)
    rfl
  exact fun h => instant u h t

theorem reference (h : sameBits u=true) (v : Word) (b : Weft.tape u (Weft.index u)=true::v) :
    frame (row u) (twinDate u v) (address u)=false ∧
    ∀r≥address u,altered u 34 (moment u 34) r=twinRow u v r := by
  have x := (alternative u h v b).2.2.2
  have y : frame (row u) (moment u 34) (address u)=true := (veto u).1
  have z : twinRow u v (address u)=false := by
    have g := x.1
    rw [y] at g
    exact Bool.eq_false_iff.mpr (Ne.symm g)
  refine ⟨z,?_⟩
  intro r l
  have a := frontAt u 34 _ (Nat.le_refl _)
  by_cases e : address u=r
  · rw [←e,z]
    have g := a.1
    rw [y] at g
    exact Bool.eq_false_iff.mpr g
  exact (a.2 r (by omega)).trans (x.2 r (by omega))

theorem controls (h : Lace.Mark.Stops u) :
    let t := lane u 34
    let s := moment u 34
    let c := runner u t
    let k := Weft.index u
    t<143 ∧ visit u t k=s ∧ c.tap (k+1)+↑s=point u 34 ∧
    s<crossing u ∧ crossing u<visit u t (k+1) ∧
    run (row u) s (point u 34)=true ∧
    run (row u) (crossing u) (site u)=true ∧ trial u 34 (crossing u) (site u)=false ∧
    Hit (trace (row u) 2) (due u) ∧ Quiet (column u 34) ∧
    (∀m j v, ¬parse c m (altered u 34 s) j (true::v)=true) ∧
    ∃v, Weft.tape u k=true::v ∧ Weft.tape u (k+1)=v++[false] ∧
      parse c (raw bob).length (frame (row u) s) k (true::v)=true ∧
      parse c (raw bob).length (twinRow u v) k (false::v)=true ∧
      frame (row u) (twinDate u v) (address u)=false ∧
      ∀r≥address u,altered u 34 s r=twinRow u v r := by
  intro t s c k
  have g := (Weft.equivalent u).mpr h
  obtain ⟨w,a,b,p,_⟩ := writes u _ (small u 34) g
  exact ⟨small u 34,(start u 34 g).1,by rw [show c.tap (k+1)=address u from rank u t];rfl,
    later u 34,within u g t,(veto u).1,(sample u).trans g,
    by rw [reversed,g];rfl,((route u).1 g).1,(veto u).2,erased u 34 g,
    w,a,b,p,(alternative u g w a).2.1,reference u g w a⟩

theorem quiet (h : ¬Lace.Mark.Stops u) :
    Quiet (trace (row u) 2) ∧ run (row u) (crossing u) (site u)=false ∧
    (∀t,visit u t (Weft.index u)<delay u+t) ∧
    (∀n,Weft.tape u n≠[] ∧
      (ForwardLoom.Bobbin.Fifo.read (Lace.Mark.input u) (ForwardLoom.Bobbin.Fifo.stamp (Lace.Mark.input u) (4+3*n))).ones.length=
        10*Lace.Mark.errors u+n*(5*Lace.Mark.errors u)) := by
  have g := Bool.eq_false_iff.mpr (mt (Weft.equivalent u).mp h)
  exact ⟨((route u).2 g).1,(sample u).trans g,earlier u g,Weft.recurrence u g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
