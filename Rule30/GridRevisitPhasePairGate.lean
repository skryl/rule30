import Rule30.GridRevisitPhasePairCheck

/-!
Two adjacent pins may be set independently, leaving every other
cell fixed. The next register receives material implication.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Pair
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenTile.Cascade (change_bit)
open HiddenTile.Relay (put)
open Bridge (Arrival)
open Packet (Has evolve)
open Ruler (frame)
open Fold (Live)

def Ready (z : Row) (j : Int) (x y : Bool) (v : List Bool) :=
  (∃ d, Strip z j width (patch (middle d) x y)) ∧ Cold z j 1199 (true::v)
def assign (z : Row) (j : Int) (x y : Bool) := put (put z (j+830) x) (j+831) y

variable {z : Row} {j : Int} {x y d : Bool} {v : List Bool}

theorem Ready.raw (h : Ready z j x y v) : z (j+830)=x ∧ z (j+831)=y := by
  obtain ⟨b,u⟩ := h.1
  have e := u 830 (by decide)
  have r := u 831 (by decide)
  rw [patch,change_bit,change_bit,if_neg (by decide),if_pos rfl] at e
  rw [patch,change_bit,if_pos rfl] at r
  exact ⟨e,r⟩

theorem Ready.write (h : Ready z j x y v) (a b : Bool) : Ready (assign z j a b) j a b v := by
  obtain ⟨s,u⟩ := h.1
  refine ⟨⟨s,?_⟩,h.2.congr ?_⟩
  · intro i l
    rw [assign,put,put,u i l,patch,patch,change_bit,change_bit,change_bit,change_bit]
    by_cases q : i=831
    · rw [if_pos q,if_pos (by omega),if_pos q]
    by_cases p : i=830
    · rw [if_neg q,if_neg (by omega),if_pos p,if_pos (by omega),if_neg q,if_pos p]
    rw [if_neg q,if_neg q,if_neg p,if_neg p,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [assign,put,put,if_neg (by omega),if_neg (by omega)]

theorem Ready.depart (h : Ready z j x y v) :
    Arrival z j 1199 (target x y) (duration x y) := by
  obtain ⟨d,b⟩ := h.1
  have u : Has (view z j) 0 width (patch (middle d) x y) := by
    intro i l
    rw [view,Int.zero_add]
    exact (b i l).symm
  have a := exit d x y
  rw [after,Bool.and_eq_true] at a
  obtain ⟨g,w⟩ := (TagRelay.Sixteen.Ending.begin u).advance a.2
  rw [Tap.plane] at g
  refine ⟨fun i l => ⟨evolve (patch (middle d) x y) i,?_,cleared a.1 l⟩,?_,?_⟩
  · intro k r
    have e := w i l k r
    rw [Tap.plane] at e
    exact e
  · intro i l
    have e := g i l
    rw [Int.zero_add] at e
    exact e.symm
  cases x <;> cases y <;> decide

theorem Ready.next (h : Ready z j x y v) : Live (frame z 1121) (j-1194) (gate x y) v := by
  have a := h.depart
  have g := Fold.pick _ ((h.2.wait a.1).rephase a.2.2) a.2.1
  have t : duration x y+(Tap.start (target x y)+1)=1121 := by cases x <;> cases y <;> decide
  have b : Tap.value (target x y)=gate x y := by cases x <;> cases y <;> decide
  rwa [←Ruler.add,t,b] at g

theorem reached (h : (Tap.out d).On z j)
    (r : Strip z (j-↑(span true)) (span true) (body true (Tap.out d).phase)) :
    Strip (frame z (time d)) (j-↑(span true)) width (patch (middle d) true d) := by
  let m := j-↑(span true)
  have u : Has (view z m) 0 (span true) (body true (Tap.out d).phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (r i l).symm
  have g : Has (view z m) (0+↑(span true)) (Tap.out d).width (Tap.out d).code := by
    intro i l
    rw [view,show m+(0+↑(span true)+↑i)=j+↑i by unfold m;omega]
    exact (h i l).symm
  have w := entry d
  rw [before,Bool.and_eq_true,decide_eq_true_eq] at w
  have b := ((TagRelay.Sixteen.Ending.begin (u.append g)).advance w.1).1
  rw [Tap.plane] at b
  intro i l
  have a := b i l
  rw [view,Int.zero_add] at a
  rw [patch,change_bit,change_bit]
  split
  · subst i;exact a.symm.trans w.2.2
  split
  · subst i;exact a.symm.trans w.2.1
  exact a.symm

theorem enter (h : Live z j d (true::true::v)) :
    Ready (frame z 655) (j-1194) true d v := by
  have a := h.depart
  have r := (h.2.wait a.1).rephase a.2.2
  rw [Cold] at r
  have z := route a.2.1 r.1 (verified _ _)
  have b := reached a.2.1 r.1
  have l : time d≤(Tap.out d).cost true := by cases d <;> decide
  have q := r.2.wait (t:=time d) (fun i k => z.2 i (by omega))
  have e : Tap.delay d+time d=655 := by cases d <;> decide
  rw [←Ruler.add,e] at b q
  refine ⟨⟨d,b⟩,q.rephase ?_⟩
  cases d <;> decide

theorem Ready.physical {t : Nat} (h : Ready (frame z t) j x y v) :
    Ready (run z t) (j+↑t) x y v := by
  obtain ⟨⟨d,g⟩,u⟩ := h
  refine ⟨⟨d,fun i l => ?_⟩,?_⟩
  · rw [show j+↑t+↑i=j+↑i+↑t by omega]
    exact g i l
  suffices ∀ (v : List Bool) (p : Nat), Cold (frame z t) j p v →
      Cold (run z t) (j+↑t) p v from this _ 1199 u
  clear g u
  intro v
  induction v generalizing j with
  | nil => intros;trivial
  | cons b v ih =>
    intro p a
    rw [Cold] at a ⊢
    rw [show j+↑t-↑(span b)=j-↑(span b)+↑t by omega]
    refine ⟨fun i l => ?_,ih _ a.2⟩
    rw [show j-↑(span b)+↑t+↑i=j-↑(span b)+↑i+↑t by omega]
    exact a.1 i l

theorem Ready.read (h : Ready z j x y v) :
    run z 1121 (j+446)=gate (z (j+830)) (z (j+831)) := by
  have e := h.next.1.raw
  rw [frame,show j-1194+519+↑(1121:Nat)=j+446 by omega] at e
  rw [h.raw.1,h.raw.2]
  exact e

theorem Ready.control (h : Ready z j x y v) (a b : Bool) :
    run (assign z j a b) 1121 (j+446)=gate a b := by
  have e := h.write a b
  rw [e.read,e.raw.1,e.raw.2]

end Rule30.Grid.Revisit.PhaseCounter.Pair
