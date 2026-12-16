import Rule30.PentaTollEastStrikeGridFifoAppendLaw

/-! A stationary report after the last symbol leaves a physical FIFO.
Words can be arbitrarily long. A generated pair survives every intervening
removal before appearing at the head. The western command stream describes
the finite input after its first bit and then repeats one fixed command. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

abbrev Command := Stem.Command
abbrev plan := Stem.plan

def load : Command → Row → Row
  | some a => pass a
  | none => Reference.load

theorem loadPins (c : Command) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (load c x) (524288+n) (load c y) := by
  cases c with
  | some a => exact passPins a h
  | none => exact Reference.loadPins h

def controller : Controller Command := ⟨load,fun c {_ _ _} h => loadPins c h⟩
def supply (p : List Bool) := controller.supply (plan p)
def install (p : List Bool) := controller.install (plan p) p.length 1 (state p 0)

variable {p : List Bool} {k : Nat} {x y : Row}

theorem cycle (p : List Bool) (k : Nat) (h : Held x (load (plan p k) y) (state p k)) :
    Stem.Cycle x y (state p (k+1)) (report p k) ∧ saved x=seen p k := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,plan,Stem.plan,if_pos l] at h
    rw [next l,show report p k=false by simp [report,show ¬p.length≤k by omega]]
    exact preliminary _ _ _ h
  rw [state,dif_neg l,plan,Stem.plan,if_neg l] at h
  obtain ⟨s,a⟩ := terminal _ h
  rw [headAfter] at a
  refine ⟨?_,a⟩
  have d : report p k=Drain.empty (post (seen p k) (k-p.length)) := by
    apply Bool.eq_iff_iff.mpr
    rw [report,decide_eq_true_eq,post,Reference.state,complete (by omega)]
    simp [show p.length≤k by omega]
  have z : seen p (k+1)=seen p k := by rw [complete (by omega),complete (by omega)]
  rw [state,dif_neg (by omega),z,show k+1-p.length=k-p.length+1 by omega,d]
  exact s

theorem slot (h : Held x (supply p k) (state p k)) :
    Stem.Cycle x (supply p (k+1)) (state p (k+1)) (report p k) ∧ saved x=seen p k :=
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
  controller.built (Stem.repeats p)
    (fun k => (runs (p:=p) (controller.seed (plan p) (state p 0) []) k).base) u

theorem seed (p u : List Bool) : Held ((install p).row u) (supply p 0) (state p 0) := by
  rw [built]
  exact controller.seed _ _ _

theorem east (p u : List Bool) (j : Int) (l : 8≤j) :
    (install p).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem readings (p u : List Bool) (k : Nat) :
    let x := (install p).row u
    run x (524288*k+69556) (-8)=report p k ∧
    Window (run x (524288*k+69537)) (report p k) ∧
    Sparse.Zone (run x (524288*k+69537)) (report p k) := by
  dsimp only
  have a := (slot (runs (seed p u) k)).1
  rw [run_add,run_add]
  exact ⟨a.contact,a.window,a.sparse⟩

theorem registers (p u : List Bool) (k : Nat) :
    let x := run ((install p).row u) (524288*k)
    x 7=(queue p k).headD false ∧ saved x=seen p k ∧ (Stem.vacant x=true ↔ queue p k=[]) := by
  have r := runs (seed p u) k
  obtain ⟨a,s⟩ := slot r
  exact ⟨(Stem.sample r 7 (by decide)).trans (head _ _),s,by rw [a.register,empty]⟩

/-- While the input still has a head, sites 7 and 2 suffice
for both the raw head and the append flag, at one tick. -/
theorem front (u : List Bool) (l : k<p.length) :
    let x := run ((install p).row u) (524288*k)
    x 7=p[k] ∧ x 2=seen p k := by
  have r := runs (seed p u) k
  rw [state,dif_pos l] at r
  exact ⟨(Stem.sample r 7 (by decide)).trans (Stem.observe _ _).1,
    (Stem.sample r 2 (by decide)).trans (Stem.observe _ _).2⟩

theorem pulse (p u : List Bool) (t : Nat) :
    Sparse.probe ((install p).row u) t ↔ ∃k,t=524288*k+70515 ∧ queue p k=[] := by
  have w : Window.Tracks ((install p).row u) (report p) := fun k => (readings p u k).2.1
  have z : Sparse.Tracks ((install p).row u) (report p) := fun k => (readings p u k).2.2
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]
  simp only [empty]

theorem exactTimes (p u : List Bool) (t : Nat) :
    Sparse.probe ((install p).row u) t ↔ p.any id=false ∧ ∃n,t=524288*(p.length+n)+70515 := by
  rw [pulse]
  simp only [←empty,report,decide_eq_true_eq]
  constructor
  · rintro ⟨k,d,h,l⟩
    exact ⟨h,k-p.length,by omega⟩
  rintro ⟨h,n,d⟩
  exact ⟨p.length+n,by omega,h,by omega⟩

theorem listener (p u : List Bool) (h : p.any id=false) (t : Nat) (l : 524288*p.length≤t) :
    ∃v,t≤v ∧ v<t+524288 ∧ v+116828<t+641116 ∧ Sparse.probe ((install p).row u) v := by
  let j := (t+453772)/524288-p.length
  exact ⟨524288*(p.length+j)+70515,by unfold j;omega,by unfold j;omega,by unfold j;omega,
    (exactTimes p u _).mpr ⟨h,j,rfl⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
