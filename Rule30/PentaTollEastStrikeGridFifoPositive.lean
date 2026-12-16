import Rule30.PentaTollEastStrikeGridFifoCyclicSimulation

/-! Report the presence of a generated pair instead of absence.
A retained bit begins high and is cleared by an active high. No
preliminary slot reports. The terminal circuit is unchanged. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Positive
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
open Cyclic (Command plan active flag)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

def card : Station.Card := ⟨.high,fun p => if p.1 || p.2 then 0 else 1,false⟩
def pass (c : Option Bool) (y : Row) := East.circuit false card.slot (Append.path c (finish y))
def load : Command → Row → Row
  | some (true,c) => pass c
  | some (false,c) => Cyclic.skip c
  | none => Reference.load

theorem loadPins (c : Command) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (load c x) (524288+n) (load c y) := by
  rcases c with _|⟨(_|_),c⟩
  · exact Reference.loadPins h
  · exact Cyclic.loadPins (some (false,c)) h
  rw [show 524288+n=69537+(439462+(15289+n)) by omega]
  exact East.supplyPins (direct:=false) card.slot (Append.pathPins c (finishPins h))

def controller : Controller Command := ⟨load,fun c {_ _ _} h => loadPins c h⟩
def supply (p : List Bool) := controller.supply (plan p)
def state (p : List Bool) (k : Nat) : Quint.Label :=
  if l : k<p.length then Stem.packet p[k] (!flag p k)
  else Closed.packet (Append.post (!flag p k) (k-p.length))
def install (p : List Bool) := controller.install (plan p) p.length 1 (state p 0)
def report (p : List Bool) (k : Nat) := decide (p.length≤k ∧ 0<Cyclic.count p p.length)

variable {x y : Row} {p : List Bool} {k : Nat}

theorem emit (c : Option Bool) (a q : Bool)
    (h : Held x (pass c y) (Stem.packet a (!q))) :
    Stem.Cycle x y (Append.following c (!(q || a))) false := by
  have j : Carries card.slot (Stem.packet a (!q)) (card.dest (a,q)) := by
    rw [Stem.packet,Bool.not_not]
    intro x y f
    exact Station.Card.ordinary (c:=card) (p:=(a,q)) rfl f
  have d : ∀i j b,East.output false (card.dest (i,j)) b=Stem.label (!(j || i)) :=
    by decide +kernel
  have r := East.round (direct:=false) (y:=Append.path c (finish y)) j h
  rw [d] at r
  obtain ⟨s,w,t,b⟩ := Append.route c (q:=!(q || a)) (y:=finish y) r
  have f := Fifo.returns b
  rw [←run_add] at s
  rw [←run_add,←run_add] at f
  have z : run x 69537 3=false :=
    (Stem.sample r 3 (by decide)).trans (Stem.layout a (!(q || a)) false).2.2
  exact ⟨s,by simp [Stem.vacant,z],w,t,f⟩

theorem next (l : k<p.length) :
    state p (k+1)=Append.following p[k+1]? (!(flag p k || (p[k] && active k))) := by
  by_cases d : k+1<p.length
  · rw [state,dif_pos d,List.getElem?_eq_getElem d,Cyclic.update l]
    rfl
  rw [state,dif_neg d,List.getElem?_eq_none (by omega),
    show k+1-p.length=0 by omega,Cyclic.update l]
  rfl

theorem cycle (p : List Bool) (k : Nat) (h : Held x (load (plan p k) y) (state p k)) :
    Stem.Cycle x y (state p (k+1)) (report p k) := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,plan,if_pos l] at h
    rw [next l,show report p k=false by simp [report,show ¬p.length≤k by omega]]
    cases a : active k
    · rw [a,load] at h
      rw [Bool.and_false,Bool.or_false]
      exact (Cyclic.ignored _ _ _ h).1
    rw [a,load] at h
    rw [Bool.and_true]
    exact emit _ _ _ h
  rw [state,dif_neg l,plan,if_neg l,load] at h
  have d : report p k=Drain.empty (Append.post (!flag p k) (k-p.length)) := by
    apply Bool.eq_iff_iff.mpr
    rw [report,decide_eq_true_eq,Append.post,Reference.state,Cyclic.fixed (show p.length≤k by omega)]
    simp [flag,show p.length≤k by omega]
  have z : flag p (k+1)=flag p k := by
    rw [Cyclic.fixed (by omega),Cyclic.fixed (show p.length≤k by omega)]
  rw [state,dif_neg (by omega),z,show k+1-p.length=k-p.length+1 by omega,d]
  exact Stem.terminal _ h

theorem slot (h : Held x (supply p k) (state p k)) :
    Stem.Cycle x (supply p (k+1)) (state p (k+1)) (report p k) :=
  cycle p k ⟨h.base.trans (controller.assembled (plan p) k),h.data⟩

theorem runs (h : Held x (supply p 0) (state p 0)) (k : Nat) :
    Held (run x (524288*k)) (supply p k) (state p k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (slot ih).next

theorem built (p u : List Bool) :
    (install p).row u=controller.row (plan p) (state p 0) u :=
  controller.built (Cyclic.repeats p)
    (fun k => (runs (p:=p) (controller.seed (plan p) (state p 0) []) k).base) u

theorem seed (p u : List Bool) : Held ((install p).row u) (supply p 0) (state p 0) := by
  rw [built]
  exact controller.seed _ _ _

theorem east (p u : List Bool) (j : Int) (l : 8≤j) :
    (install p).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem front (u : List Bool) (l : k<p.length) :
    let x := run ((install p).row u) (524288*k)
    x 7=p[k] ∧ x 2=(!flag p k) := by
  have a := runs (seed p u) k
  rw [state,dif_pos l] at a
  exact ⟨(Stem.sample a 7 (by decide)).trans (Stem.observe _ _).1,
    (Stem.sample a 2 (by decide)).trans (Stem.observe _ _).2⟩

theorem pulse (p u : List Bool) (t : Nat) :
    Sparse.probe ((install p).row u) t ↔ ∃k,t=524288*k+70515 ∧ report p k=true := by
  have w : Window.Tracks ((install p).row u) (report p) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p u) k)).window
  have z : Sparse.Tracks ((install p).row u) (report p) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p u) k)).sparse
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]

theorem exactTimes (p u : List Bool) (t : Nat) :
    Plate.alarm.fires (run ((install p).row u) t) ↔ ∃k,t=524288*k+69537 ∧ report p k=true := by
  refine Plate.exactTimes (pulse p u) ?_ t
  intro k e
  have a := runs (seed p u) k
  rw [run_add,run_add]
  refine ⟨?_,(slot a).contact.trans e⟩
  have v : Held (run ((install p).row u) (524288*k))
      (load (plan p k) (supply p (k+1))) (state p k) :=
    ⟨a.base.trans (controller.assembled (plan p) k),a.data⟩
  rw [report,decide_eq_true_eq] at e
  rw [plan,if_neg (by omega),load,state,dif_neg (by omega)] at v
  exact Plate.regular v

theorem criterion (p u : List Bool) (t : Nat) :
    Plate.alarm.fires (run ((install p).row u) t) ↔
      0<Cyclic.count p p.length ∧ ∃d,t=524288*(p.length+d)+69537 := by
  rw [exactTimes]
  simp only [report,decide_eq_true_eq]
  constructor
  · rintro ⟨k,e,l,h⟩
    exact ⟨h,k-p.length,by omega⟩
  rintro ⟨h,d,e⟩
  exact ⟨p.length+d,e,by omega,h⟩

theorem eventually (p u : List Bool) :
    Plate.alarm.eventually ((install p).row u) ↔ 0<Cyclic.count p p.length := by
  constructor
  · rintro ⟨t,h⟩
    exact ((criterion p u t).mp h).1
  intro h
  exact ⟨_,(criterion p u _).mpr ⟨h,0,rfl⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Positive
