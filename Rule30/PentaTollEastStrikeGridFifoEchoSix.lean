import Rule30.PentaTollEastStrikeGridFifoEchoStep
import Rule30.PentaTollEastStrikeGridFifoEchoDetector
import Rule30.PentaTollEastStrikeGridFifoEchoSource

/-! A four-site observer with two consecutive frames. Read 0111 now,
then require 10 at the two middle sites. A match is impossible when
the observer moves by −1, 1 or 2. The six tests require no date. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Step
open HiddenTile ForwardLoom.B75
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Two.Feedback.Control
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 750

def front (x : Row) (i : Int) := x (i-1)=false ∧ x i=true ∧ x (i+1)=true ∧ x (i+2)=true
def rear (x : Row) (i : Int) := x i=true ∧ x (i+1)=false
def heard (x : Row) (t : Nat) :=
  front (run x t) (center t) ∧ rear (run x (t+1)) (center (t+1))

variable {x y : Row} {i : Int} {t p j : Nat}

theorem next (v : front x i) :
    Rule30.step x i=true ∧ Rule30.step x (i+1)=false ∧ Rule30.step x (i+2)=false := by
  rcases v with ⟨a,b,c,d⟩
  simp only [Rule30.step,localRule,show i+1-1=i by omega,show i+1+1=i+2 by omega,
    show i+2-1=i+1 by omega,a,b,c,d,Bool.true_or]
  decide

theorem validate (x : Row) (t : Nat) :
    heard x t ↔ paused t ∧ front (run x t) (center t) := by
  rw [heard,run,rear]
  constructor
  · rintro ⟨v,a,b⟩
    obtain ⟨k,l,u⟩ := next v
    refine ⟨?_,v⟩
    by_cases e : paused t
    · exact e
    rcases directions e with c|c|c
    · rw [c,show center t-1+1=center t by omega,k] at b
      contradiction
    · rw [c,l] at a
      contradiction
    rw [c,u] at a
    contradiction
  rintro ⟨e,v⟩
  rw [(hold e).2.1]
  exact ⟨v,(next v).1,(next v).2.1⟩

theorem loaded (h : Quint.Loaded x y 1) : front (run x 19) (-8) := by
  have a := h.middle
  rw [Dense.load,Dense.load] at a
  obtain ⟨f,_⟩ := Routing.Op.readied (Dense.shielded Quint.guards.2) a.base
  have z : Has (Recurrent.frame x 1) (-19) 19 286418 := f
  have b := (z.append a.word).after (m:=14) 6 (by decide +kernel)
  have u : Recurrent.frame x 1=Fir.view (run x 13) (-6) := by
    funext r
    rw [Recurrent.frame,Fir.view]
    congr 1
    omega
  have d (n : Nat) (l : n<14) : run x 19 (-19+n)=
      (evolve (join 1 19 286418 (Quint.word 1)) 6).testBit n := by
    have r := b n l
    rw [u,Fir.view_run,Fir.view,←run_add,show (13:Nat)+6=19 by decide,
      show (-6:Int)+(-19+↑(6:Nat)+↑n)= -19+↑n by omega] at r
    exact r.symm
  exact ⟨(d 10 (by decide)).trans (by decide +kernel),
    (d 11 (by decide)).trans (by decide +kernel),
    (d 12 (by decide)).trans (by decide +kernel),
    (d 13 (by decide)).trans (by decide +kernel)⟩

theorem ready (v : Plate.Ready x) (e : run x 19 (-8)=true) : front (run x 19) (-8) := by
  obtain ⟨r,i,h⟩ := v
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker r))) i := h
  have a := f.pulse.symm.trans e
  rw [Quint.high,decide_eq_true_eq] at a
  subst i
  exact loaded f

theorem copy (h : clear x) (l : goal j+17<j) :
    front (run x (2^j+goal j)) (center (2^j+goal j)) ↔ front (run x (goal j)) (-8) := by
  rw [(schedule l).2,front,front]
  let u : Int := ↑(2^j:Nat)
  rw [show u-8-1= -8-1+u by omega,show u-8+1= -8+1+u by omega,
    show u-8+2= -8+2+u by omega,show u-8= -8+u by omega]
  unfold u
  rw [Walk.carry h (by omega),Walk.carry h (by omega),Walk.carry h (by omega),Walk.carry h (by omega)]

theorem replay (h : clear x) (t : Nat) :
    heard x t ↔ ∃j,goal j+17<j ∧ t=2^j+goal j ∧ front (run x (goal j)) (-8) := by
  rw [validate]
  constructor
  · rintro ⟨l,v⟩
    have w := (hold l).2.2
    refine ⟨_,l.1,w,(copy h l.1).mp ?_⟩
    rwa [←w]
  rintro ⟨j,l,rfl,v⟩
  exact ⟨(schedule l).1,(copy h l).mpr v⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Step
