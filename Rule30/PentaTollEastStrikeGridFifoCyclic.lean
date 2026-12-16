import Rule30.PentaTollEastStrikeGridFifoCyclicLaw

/-! An occupancy quotient of the homogeneous generated suffix.
The register is true iff there is at least one pending pair. The
western commands read the original suffix literally and alternate
between enabling and suppressing production. The repeating tail
has no dependency on the number of pairs produced. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cyclic
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

abbrev Command := Option (Bool × Option Bool)

def skip (c : Option Bool) (y : Row) := East.circuit false Stem.card.slot (Append.path c (finish y))
def load : Command → Row → Row
  | some (true,c) => Append.pass c
  | some (false,c) => skip c
  | none => Reference.load

theorem loadPins (c : Command) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (load c x) (524288+n) (load c y) := by
  rcases c with _|⟨(_|_),c⟩
  · exact Reference.loadPins h
  · rw [show 524288+n=69537+(439462+(15289+n)) by omega]
    exact East.supplyPins (direct:=false) Stem.card.slot (Append.pathPins c (finishPins h))
  exact Append.passPins c h

def controller : Controller Command := ⟨load,fun c {_ _ _} h => loadPins c h⟩
def plan (p : List Bool) (k : Nat) : Command :=
  if k<p.length then some (active k,p[k+1]?) else none
def supply (p : List Bool) := controller.supply (plan p)
def state (p : List Bool) (k : Nat) : Quint.Label :=
  if l : k<p.length then Stem.packet p[k] (flag p k)
  else Closed.packet (Append.post (flag p k) (k-p.length))
def install (p : List Bool) := controller.install (plan p) p.length 1 (state p 0)
def report (p : List Bool) (k : Nat) := decide (p.length≤k ∧ flag p p.length=false)

variable {x y : Row} {p : List Bool} {k : Nat}

theorem repeats (p : List Bool) : Controller.Repeats (plan p) p.length 1 :=
  ⟨by decide,fun i l => by rw [plan,plan,if_neg (by omega),if_neg (by omega)]⟩

theorem ignored (c : Option Bool) (a q : Bool) (h : Held x (skip c y) (Stem.packet a q)) :
    Stem.Cycle x y (Append.following c q) false ∧ Append.saved x=q := by
  have r := East.round (direct:=false) (y:=Append.path c (finish y)) (Stem.launch a q) h
  rw [(Stem.layout a q (East.pin x)).1] at r
  obtain ⟨s,w,t,j⟩ := Append.route c (q:=q) (y:=finish y) r
  have f := Fifo.returns j
  rw [←run_add] at s
  rw [←run_add,←run_add] at f
  have d : run x 69537 3=false :=
    (Stem.sample r 3 (by decide)).trans (Stem.layout a q false).2.2
  refine ⟨⟨s,by simp [Stem.vacant,d],w,t,f⟩,?_⟩
  rw [Append.saved,d,if_neg (by decide)]
  exact (Stem.sample h 2 (by decide)).trans (Stem.observe a q).2

theorem next (l : k<p.length) :
    state p (k+1)=Append.following p[k+1]? (flag p k || (p[k] && active k)) := by
  by_cases d : k+1<p.length
  · rw [state,dif_pos d,List.getElem?_eq_getElem d,update l]
    rfl
  rw [state,dif_neg d,List.getElem?_eq_none (by omega),
    show k+1-p.length=0 by omega,update l]
  rfl

theorem cycle (p : List Bool) (k : Nat) (h : Held x (load (plan p k) y) (state p k)) :
    Stem.Cycle x y (state p (k+1)) (report p k) ∧ Append.saved x=flag p k := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,plan,if_pos l] at h
    rw [next l,show report p k=false by simp [report,show ¬p.length≤k by omega]]
    cases a : active k
    · rw [a,load] at h
      rw [Bool.and_false,Bool.or_false]
      exact ignored _ _ _ h
    rw [a,load] at h
    rw [Bool.and_true]
    exact Append.preliminary _ _ _ h
  rw [state,dif_neg l,plan,if_neg l,load] at h
  obtain ⟨s,a⟩ := Append.terminal _ h
  rw [Append.headAfter] at a
  refine ⟨?_,a⟩
  have d : report p k=Drain.empty (Append.post (flag p k) (k-p.length)) := by
    apply Bool.eq_iff_iff.mpr
    rw [report,decide_eq_true_eq,Append.post,Reference.state,fixed (show p.length≤k by omega)]
    simp [show p.length≤k by omega]
  have z : flag p (k+1)=flag p k := by rw [fixed (by omega),fixed (show p.length≤k by omega)]
  rw [state,dif_neg (by omega),z,show k+1-p.length=k-p.length+1 by omega,d]
  exact s

theorem slot (h : Held x (supply p k) (state p k)) :
    Stem.Cycle x (supply p (k+1)) (state p (k+1)) (report p k) ∧ Append.saved x=flag p k :=
  cycle p k ⟨h.base.trans (controller.assembled (plan p) k),h.data⟩

theorem runs (h : Held x (supply p 0) (state p 0)) (k : Nat) :
    Held (run x (524288*k)) (supply p k) (state p k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (slot ih).1.next

theorem built (p u : List Bool) :
    (install p).row u=controller.row (plan p) (state p 0) u :=
  controller.built (repeats p)
    (fun k => (runs (p:=p) (controller.seed (plan p) (state p 0) []) k).base) u

theorem seed (p u : List Bool) : Held ((install p).row u) (supply p 0) (state p 0) := by
  rw [built]
  exact controller.seed _ _ _

theorem east (p u : List Bool) (j : Int) (l : 8≤j) :
    (install p).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem head (p : List Bool) (k : Nat) :
    (Two.Feedback.Five.packet (state p k)).testBit 7=(tape p k).headD false := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,before l,(Stem.observe _ _).1]
    rfl
  rw [state,dif_neg l,(Closed.observe _).1,Append.headAfter,headAfter (by omega)]

theorem vacant (p : List Bool) (k : Nat) : report p k=true ↔ tape p k=[] := by
  rw [report,decide_eq_true_eq,empty]

theorem registers (p u : List Bool) (k : Nat) :
    let x := run ((install p).row u) (524288*k)
    x 7=(tape p k).headD false ∧ Append.saved x=flag p k ∧
      (Stem.vacant x=true ↔ tape p k=[]) := by
  have r := runs (seed p u) k
  obtain ⟨a,s⟩ := slot r
  exact ⟨(Stem.sample r 7 (by decide)).trans (head _ _),s,by rw [a.register,vacant]⟩

theorem pulse (p u : List Bool) (t : Nat) :
    Sparse.probe ((install p).row u) t ↔ ∃k,t=524288*k+70515 ∧ tape p k=[] := by
  have w : Window.Tracks ((install p).row u) (report p) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p u) k)).1.window
  have z : Sparse.Tracks ((install p).row u) (report p) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p u) k)).1.sparse
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]
  simp only [vacant]

theorem exactTimes (p u : List Bool) (t : Nat) :
    Plate.alarm.fires (run ((install p).row u) t) ↔ ∃k,t=524288*k+69537 ∧ tape p k=[] := by
  refine Plate.exactTimes (pulse p u) ?_ t
  intro k q
  have e := (vacant _ _).mpr q
  have a := runs (seed p u) k
  rw [run_add,run_add]
  refine ⟨?_,(slot a).1.contact.trans e⟩
  have v : Held (run ((install p).row u) (524288*k))
      (load (plan p k) (supply p (k+1))) (state p k) :=
    ⟨a.base.trans (controller.assembled (plan p) k),a.data⟩
  have d := ((empty p k).mp q).1
  rw [plan,if_neg (by omega),load,state,dif_neg (by omega)] at v
  exact Plate.regular v

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cyclic
