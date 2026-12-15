import Rule30.TwoFiveRearmLane

/-! At the same time for both inputs, the last of arbitrarily
many geometric openings executes its signed update exactly for
a low input. All earlier openings hold their value. -/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor (tick)
open Rotor.Front (shift Fits)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Direction (prepared strike Timer gateWord)
open Direction.Cascade (aim)
open Ruler (frame)

def control (n : Nat) := aim (pad n) (prepared false true false) 201 43 17

def Armed (x : Row) (n : Nat) :=
  (∀ i, 184≤i → i<pin n → x i=control n i) ∧ x (pin n+1)=true

def blank (x : Row) : Row := fun i => if i<201 then frame x 43 i else stock 58 i
def hit (x : Row) (n i : Nat) := !x (pin n) && decide (i=n)

variable {x : Row} {n i : Nat}

theorem Armed.feed (h : Armed x n) : Feed x n := by
  refine ⟨?_,h.2⟩
  intro j lo hi
  rw [h.1 j (by omega) hi,control,aim.outside _ _ _ _ _ _ (by omega)]

theorem Armed.lower (h : Armed x n) (j : Int) (lo : 184≤j) (hi : j<201) :
    frame x 43 j=prepared false true false j := by
  have e : frame x 43 j=frame (control n) 43 j :=
    light_cone (fun u low high => h.1 u (by omega) (by unfold pin stop;omega))
  exact e.trans (aim.correct _ _ _ _ _ _ (by omega) hi)

theorem Armed.timer (h : Armed x n) (q : x (pin n)=false) :
    Timer (frame x 43) n false true false :=
  ⟨early h.feed q (h.lower _ (by decide) (by decide)),h.lower⟩

theorem high (x : Row) (t : Nat) (j : Int) (hj : 201≤j) :
    frame (blank x) t j=stock (58+t) j := by
  rw [←phase]
  exact Ruler.same (fun i hi => if_neg (by omega : ¬i<201)) t j hj

theorem Armed.standard (h : Armed x n) (j : Int) (lo : 184≤j) :
    blank x j=prepared false true false j := by
  by_cases hi : j<201
  · exact (if_pos hi).trans (h.lower j lo hi)
  have e := (prepared.edge false true false).2 (j-201) (by omega)
  rw [shift,Int.sub_add_cancel] at e
  rw [blank,if_neg hi,e,stock,stock]
  exact bit.same (by omega)

theorem Armed.shadow (h : Armed x n) (q : x (pin n)=true) (t : Nat) (ht : t≤strike n)
    (j : Int) (hj : j≤203) : frame (frame x 43) t j=frame (blank x) t j := by
  induction t generalizing j with
  | zero =>
    by_cases lo : j<201
    · rw [Ruler.origin,Ruler.origin,blank,if_pos lo]
    exact (late h.feed q _ ht _ (by omega) hj).trans (high _ _ _ (by omega)).symm
  | succ t ih =>
    by_cases lo : j<201
    · rw [Ruler.add,Ruler.add,tick,tick,ih (by omega) _ hj,
        ih (by omega) _ (by omega),ih (by omega) _ (by omega)]
    exact (late h.feed q _ ht _ (by omega) hj).trans (high _ _ _ (by omega)).symm

theorem Armed.quiet (h : Armed x n) (t : Nat) (ht : t<strike n)
    (j : Int) (hj : j<201) : frame (frame x 43) t j=frame (blank x) t j := by
  cases q : x (pin n) with
  | true => exact h.shadow q _ (by omega) _ (by omega)
  | false =>
    have e := prepared.edge false true false
    have a (i : Int) (hi : -1≤i) :
        shift (blank x) 201 i=shift (prepared false true false) 201 i := h.standard _ (by omega)
    have f : Rightmost (shift (blank x) 201) (stock 820) (-1) :=
      ⟨by rw [a _ (by decide)];exact e.1,fun i hi => (a i (by omega)).trans (e.2 _ hi)⟩
    exact (h.timer q).1.sameLower f (fun _ hi => (if_pos hi).symm) t
      (by unfold strike at ht;unfold Direction.count;omega) _ hj

theorem Armed.launch (h : Armed x n) (le : i≤n) (j : Int) (lo : 184≤j) (hi : j<201) :
    frame (frame x 43) (129280*i) j=prepared false true false j := by
  rw [h.quiet _ (by unfold strike;omega) j hi,Ruler.same h.standard _ j lo,
    prepared.returns _ _ _ _ _ lo]

private theorem plainGate (i : Nat) :
    Fits (frame (prepared false true false) (strike i)) 184 20 (gateWord false true false false) := by
  let y := Direction.loadCount (i+1) false true false
  have f := Direction.loadCount.ready (i+1) false true false
  have a := f.interface (m:=i) (by omega)
  rw [decide_eq_false (by omega : i≠i+1)] at a
  intro j hi
  by_cases lo : (184:Int)+j<201
  · rw [←f.1.sameLower (prepared.edge false true false) f.2 (strike i)
      (by unfold strike Direction.count;omega) _ lo]
    exact a j hi
  have std (u : Int) (hu : 201≤u) : prepared false true false u=stock 58 u := by
    have e := (prepared.edge false true false).2 (u-201) (by omega)
    rw [shift,Int.sub_add_cancel] at e
    rw [e,stock,stock];exact bit.same (by omega)
  rw [Ruler.same std _ _ (by omega),phase,stock,
    bit.same (j:=95+184+j+11*↑(58+5910:Nat)) (by unfold strike;omega)]
  rcases (show j=17 ∨ j=18 ∨ j=19 by omega) with rfl|rfl|rfl <;> decide

theorem Armed.gate (h : Armed x n) (le : i≤n) :
    Fits (frame (frame x 43) (strike i)) 184 20 (gateWord false true false (hit x n i)) := by
  cases q : x (pin n) with
  | false =>
    have a := Transfer.entrance ((h.timer q).remaining le)
    rw [←Ruler.add,show decide (n-i=0)=hit x n i by
      simp only [hit,q,Bool.not_false,Bool.true_and];exact decide_eq_decide.mpr (by omega)] at a
    exact a
  | true =>
    rw [hit,q,Bool.not_true,Bool.false_and]
    intro j hi
    rw [h.shadow q _ (by unfold strike;omega) _ (by omega),Ruler.same h.standard _ _ (by omega)]
    exact plainGate i _ hi

theorem Armed.pulse (h : Armed x n) (le : i≤n) :
    frame (frame x 43) (strike i+1) 200=hit x n i := by
  have g := h.gate le
  have a := g 16 (by decide)
  have b := g 17 (by decide)
  have c := g 18 (by decide)
  change frame _ _ 200=_ at a
  change frame _ _ 201=_ at b
  change frame _ _ 202=_ at c
  rw [Ruler.add,tick,show (200:Int)+1=201 by decide,show (200:Int)+2=202 by decide,a,b,c]
  cases hit x n i <;> decide

end Rule30.Two.Feedback.Five.Rearm
