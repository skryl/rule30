import Rule30.PentaTollEastStrikeGridFifoStemPath

/-! A FIFO with an arbitrary nonempty initial word. The western
stock may depend on the finite interior of the word. Initial head
and final symbol travel in the eight-cell packet. Each tick of the
induced FIFO removes the actual head at site 7. A singleton one
appends two ones and all other removals append nothing. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Stem
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

abbrev Command := Option (Option Bool)
def load : Command → Row → Row
  | some a => pass a
  | none => Reference.load

theorem loadPins (c : Command) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (load c x) (524288+n) (load c y) := by
  cases c with
  | some a => exact passPins a h
  | none => exact Reference.loadPins h

def controller : Controller Command := ⟨load,fun c {_ _ _} h => loadPins c h⟩
def plan (p : List Bool) (k : Nat) : Command :=
  if k<p.length then some p[k+1]? else none
def supply (p : List Bool) := controller.supply (plan p)
def state (p : List Bool) (b : Bool) (k : Nat) : Quint.Label :=
  if l : k<p.length then packet p[k] b else Closed.packet (Closed.held b (k-p.length))
def word (p : List Bool) (b : Bool) (k : Nat) :=
  p.drop k ++ contents (Closed.held b (k-p.length))
def report (p : List Bool) (b : Bool) (k : Nat) := decide (b=false ∧ p.length<k)
def install (p : List Bool) (b : Bool) :=
  controller.install (plan p) p.length 1 (state p b 0)

variable {p : List Bool} {b : Bool} {k : Nat} {x y : Row}

theorem repeats (p : List Bool) : Controller.Repeats (plan p) p.length 1 :=
  ⟨by decide,fun i l => by rw [plan,plan,if_neg (by omega),if_neg (by omega)]⟩

theorem first (b : Bool) : contents (Closed.held b 0)=[b] := by cases b <;> rfl

theorem initial (p : List Bool) (b : Bool) : word p b 0=p++[b] := by
  simp [word,first]

theorem before (l : k<p.length) :
    word p b k=p[k]::(p.drop (k+1)++[b]) := by
  rw [word,List.drop_eq_getElem_cons l,Nat.sub_eq_zero_of_le (Nat.le_of_lt l),first]
  rfl

theorem remaining (l : p.length≤k) :
    word p b k=contents (Closed.held b (k-p.length)) := by
  rw [word,List.drop_eq_nil_of_le l,List.nil_append]

theorem law (p : List Bool) (b : Bool) (k : Nat) :
    word p b (k+1)=Fifo.step (word p b k) false := by
  by_cases l : k<p.length
  · have f : word p b k≠[true] := by
      intro h
      have e := congrArg List.length h
      rw [before l] at e
      simp at e
    rw [Fifo.step,if_neg f,before l,List.tail_cons,List.append_nil,
      word,Nat.sub_eq_zero_of_le (by omega),first]
  rw [remaining (by omega),remaining (by omega),
    show k+1-p.length=k-p.length+1 by omega,Closed.law]

theorem empty (p : List Bool) (b : Bool) (k : Nat) :
    report p b k=true ↔ word p b k=[] := by
  by_cases l : k<p.length
  · rw [before l,report]
    simp [show ¬p.length<k by omega]
  rw [remaining (by omega),←(Drain.layout _ false).2.2,Reference.state,report,decide_eq_true_eq]
  exact and_congr_right fun _ => by omega

theorem head (p : List Bool) (b : Bool) (k : Nat) :
    (Two.Feedback.Five.packet (state p b k)).testBit 7=(word p b k).headD false := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,before l,(observe _ _).1]
    rfl
  rw [state,dif_neg l,remaining (by omega)]
  exact (Closed.observe _).1

theorem next (b : Bool) (l : k<p.length) :
    state p b (k+1)=following p[k+1]? b := by
  by_cases d : k+1<p.length
  · rw [state,dif_pos d,List.getElem?_eq_getElem d]
    rfl
  rw [state,dif_neg d,List.getElem?_eq_none (by omega),
    show k+1-p.length=0 by omega]
  rfl

theorem cycle (p : List Bool) (b : Bool) (k : Nat)
    (h : Held x (load (plan p k) y) (state p b k)) :
    Cycle x y (state p b (k+1)) (report p b k) := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,plan,if_pos l] at h
    rw [next _ l,show report p b k=false by simp [report,show ¬p.length<k by omega]]
    exact preliminary _ _ _ h
  rw [state,dif_neg l,plan,if_neg l] at h
  have d : report p b k=Drain.empty (Closed.held b (k-p.length)) := by
    apply Bool.eq_iff_iff.mpr
    rw [report,decide_eq_true_eq,Reference.state]
    exact and_congr_right fun _ => by omega
  rw [state,dif_neg (by omega),show k+1-p.length=k-p.length+1 by omega,Closed.held,d]
  exact terminal _ h

theorem slot (h : Held x (supply p k) (state p b k)) :
    Cycle x (supply p (k+1)) (state p b (k+1)) (report p b k) :=
  cycle p b k ⟨h.base.trans (controller.assembled (plan p) k),h.data⟩

theorem runs (h : Held x (supply p 0) (state p b 0)) (k : Nat) :
    Held (run x (524288*k)) (supply p k) (state p b k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (slot ih).next

theorem built (p : List Bool) (b : Bool) (u : List Bool) :
    (install p b).row u=controller.row (plan p) (state p b 0) u :=
  controller.built (repeats p)
    (fun k => (runs (p:=p) (b:=b) (controller.seed (plan p) (state p b 0) []) k).base) u

theorem seed (p : List Bool) (b : Bool) (u : List Bool) :
    Held ((install p b).row u) (supply p 0) (state p b 0) := by
  rw [built]
  exact controller.seed _ _ _

theorem east (p : List Bool) (b : Bool) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p b).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem registers (p : List Bool) (b : Bool) (u : List Bool) (k : Nat) :
    let x := run ((install p b).row u) (524288*k)
    x 7=(word p b k).headD false ∧ (vacant x=true ↔ word p b k=[]) ∧
      (run x 69556 (-8)=true ↔ word p b k=[]) := by
  have r := runs (seed p b u) k
  have a := slot r
  exact ⟨(sample r 7 (by decide)).trans (head _ _ _),
    by rw [a.register,empty],by rw [a.contact,empty]⟩

theorem pulse (p : List Bool) (b : Bool) (u : List Bool) (t : Nat) :
    Sparse.probe ((install p b).row u) t ↔ ∃k,t=524288*k+70515 ∧ word p b k=[] := by
  have w : Window.Tracks ((install p b).row u) (report p b) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p b u) k)).window
  have z : Sparse.Tracks ((install p b).row u) (report p b) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p b u) k)).sparse
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]
  simp only [empty]

theorem exactTimes (p : List Bool) (b : Bool) (u : List Bool) (t : Nat) :
    Sparse.probe ((install p b).row u) t ↔ b=false ∧ ∃n,t=524288*(p.length+n)+594803 := by
  rw [pulse]
  simp only [←empty,report,decide_eq_true_eq]
  constructor
  · rintro ⟨k,d,h,l⟩
    exact ⟨h,k-p.length-1,by omega⟩
  rintro ⟨h,n,d⟩
  exact ⟨p.length+n+1,by omega,h,by omega⟩

theorem listener (p u : List Bool) (t : Nat) (l : 524288*(p.length+1)≤t) :
    ∃v,t≤v ∧ v<t+524288 ∧ v+116828<t+641116 ∧ Sparse.probe ((install p false).row u) v := by
  let j := (t-70516)/524288-p.length
  exact ⟨524288*(p.length+j)+594803,by unfold j;omega,by unfold j;omega,by unfold j;omega,
    (exactTimes p false u _).mpr ⟨rfl,j,rfl⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Stem
