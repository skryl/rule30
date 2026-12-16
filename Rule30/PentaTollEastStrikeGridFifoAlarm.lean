import Rule30.PentaTollEastStrikeGridFifoAppendControl
import Rule30.PentaTollEastStrikeGridFifoGuard

/-! A single contiguous fixed spatial word for the five-label FIFO.
Every occurrence, even on an arbitrary row, forces the 18 future
sensor values. The unbounded unknown eastern continuation can be
retained verbatim. The light cone needs only 118687 western cells. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Plate
open ForwardLoom.B75
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

def block (a : Int) (n : Nat) (r : Row) : Detector where
  start := a
  pattern := List.ofFn fun i : Fin (n+1) => r (a+↑i.val)
  nonempty := by simp

theorem blockLength (a : Int) (n : Nat) (r : Row) :
    (block a n r).pattern.length=n+1 := by simp [block]

theorem blockBit (a : Int) (n : Nat) (r : Row) (i : Fin (block a n r).pattern.length) :
    (block a n r).pattern.get i=r (a+↑i.val) := by
  simp only [block,List.get_eq_getElem,List.getElem_ofFn]

theorem blockFires (a : Int) (n : Nat) (r x : Row) :
    (block a n r).fires x ↔ ∀j,a≤j → j≤a+n → x j=r j := by
  constructor
  · intro h j l u
    let i : Fin (block a n r).pattern.length := ⟨(j-a).toNat,by rw [blockLength];omega⟩
    have e : x (a+↑i.val)=r (a+↑i.val) := (h i).trans (blockBit a n r i)
    rwa [show a+↑i.val=j by unfold i;dsimp;omega] at e
  intro h i
  rw [blockBit]
  have e : i.val<n+1 := Nat.lt_of_lt_of_eq i.isLt (blockLength a n r)
  exact h (a+↑i.val) (by omega) (by omega)

def strip (y : Row) := Quint.primary (Strike.pack Drain.front (marker y))
def west := Drain.path (fun _ => false)
def model : Row := fun j => if j<0 then west j else (Two.Feedback.Five.packet 1).testBit j.toNat
def alarm : Detector := block (-118687) 118694 model

theorem width : alarm.pattern.length=118695 := blockLength _ _ _

theorem range (x : Row) : alarm.fires x ↔ ∀j,-118687≤j → j≤7 → x j=model j :=
  blockFires (-118687) 118694 model x

theorem pins (y : Row) : Pins (strip y) 128126 west := by
  have a : Pins y 0 (Strike.pack Drain.back (fun _ => false)) :=
    fun j l u => False.elim (by omega)
  have f := Quint.primaryPins (packPins Drain.front (markerPins a))
  rw [Drain.lengths.1] at f
  exact f

variable {x y : Row} {i : Quint.Label} {t : Nat}

theorem showPlate (h : Held x (strip y) 1) : alarm.fires x := by
  apply (range _).mpr
  intro j l u
  by_cases c : j<0
  · rw [model,if_pos c,h.base j c]
    exact pins y j (by omega) c
  rw [model,if_neg c]
  have r := (h.data j.toNat (by omega)).symm
  rwa [show 0+(j.toNat:Int)=j by omega] at r

def extend (x : Row) : Row := fun j => if j<0 then west j else x j

theorem loaded (h : alarm.fires x) : Held (extend x) west 1 := by
  constructor
  · intro j l
    rw [extend,if_pos l]
  intro k l
  have d := (range _).mp h k (by omega) (by omega)
  rw [model,if_neg (by omega),Int.toNat_ofNat] at d
  rw [Int.zero_add,extend,if_neg (by omega)]
  exact d.symm

theorem cone (h : alarm.fires x) (d : Nat) (b : d≤117806) :
    run x d Strike.site=run (extend x) d Strike.site := by
  apply light_cone
  intro j l _
  unfold Strike.site at l
  by_cases c : j<0
  · have z := (range _).mp h j (by omega) (by omega)
    rw [model,if_pos c] at z
    rw [extend,if_pos c]
    exact z
  rw [extend,if_neg c]

theorem taps (h : alarm.fires x) (l : t≤114189) (z : Sparse.taps (extend x) t) :
    Sparse.taps x t := by
  refine ⟨(cone h _ (by omega : t+486≤117806)).trans z.1,?_⟩
  intro j
  exact (cone h _ (by omega : t+(82+505*j.val)≤117806)).trans (z.2 j)

/-- No installation hypothesis. A single spatial occurrence forces
the two nine-tap tests, regardless of the exterior on either side. -/
theorem forces (h : alarm.fires x) : Sparse.probe x 978 := by
  have w : Window (extend x) true :=
    (Drain.route (j:=1) (y:=fun _ => false) (loaded h)).2.1
  obtain ⟨_,e,g⟩ := w.guard
  have a := w.signal.shows rfl
  have b := g.shows (e rfl)
  rw [←run_add] at a b
  exact ⟨taps h (by decide) (Sparse.fewer (Strike.confirms a)),
    taps h (by decide) (Sparse.fewer (Strike.confirms b))⟩

theorem future (h : alarm.fires (run x t)) : Sparse.probe x (t+978) := by
  obtain ⟨u,v⟩ := forces h
  rw [Sparse.probe,Sparse.shift,Nat.add_assoc,Sparse.shift x]
  exact ⟨u,v⟩

def Ready (x : Row) := ∃y i,Held x (strip y) i

theorem fires (h : Ready x) (q : run x 19 (-8)=true) : alarm.fires x := by
  obtain ⟨v,j,r⟩ := h
  have f : Quint.Loaded x (target (Strike.pack Drain.front (marker v))) j := r
  have g := f.pulse.symm.trans q
  rw [Quint.high,decide_eq_true_eq] at g
  subst j
  exact showPlate r

theorem exactTimes {P : Nat → Prop}
    (p : ∀t,Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ P k)
    (r : ∀k,P k → Ready (run x (524288*k+69537)) ∧ run x (524288*k+69556) (-8)=true)
    (t : Nat) : alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ P k := by
  constructor
  · intro h
    obtain ⟨k,e,q⟩ := (p _).mp (future h)
    exact ⟨k,by omega,q⟩
  rintro ⟨k,rfl,q⟩
  obtain ⟨h,g⟩ := r k q
  apply fires h
  rw [←run_add,show 524288*k+69537+19=524288*k+69556 by omega]
  exact g

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Plate
