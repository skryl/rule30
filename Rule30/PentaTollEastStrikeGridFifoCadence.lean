import Rule30.PentaTollEastStrikeGridFifoCadencePath

/-! A recurrent receiver with a first-hit alarm. In live pairs of
slots, the physical states are 11 and 1. After a grant, each pair
contains 0 and empty. The last word reports and repeats. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
open Routing.Op (LeftEq)
open Two.Feedback.Five (Held)
abbrev Program := Admission.Program
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 720

def install (p : Program) (n r : Nat) := controller.install p n r (Bell.packet 3)
def supply (p : Program) := controller.supply p
def hit (p : Program) (x : Row) (j : Nat) :=
  Admission.apply (p (2*j+1)) (pickup x (2*j+1))
def seen (p : Program) (x : Row) : Nat → Bool
  | 0 => false
  | j+1 => seen p x j || hit p x j

def before (b : Bool) : StrikePort.Digit := if b then 0 else 3
def after (b : Bool) : StrikePort.Digit := if b then 2 else 1
def state (p : Program) (x : Row) (k : Nat) :=
  if k%2=0 then before (seen p x (k/2)) else after (seen p x (k/2))
def event (p : Program) (x : Row) (k : Nat) := Drain.empty (state p x k)
def initial (p : Program) (x : Row) := Held x (supply p 0) (Bell.packet 3)
def atSlot (p : Program) (x : Row) (k : Nat) :=
  Held (run x (524288*k)) (supply p k) (Bell.packet (state p x k))

variable {x : Row} {p : Program} {n r k : Nat}

theorem even (p : Program) (x : Row) (j : Nat) : state p x (2*j)=before (seen p x j) := by
  rw [state,if_pos (by omega),show 2*j/2=j by omega]

theorem odd (p : Program) (x : Row) (j : Nat) : state p x (2*j+1)=after (seen p x j) := by
  rw [state,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem law (p : Program) (x : Row) (k : Nat) :
    advance (state p x k) (Admission.apply (p k) (pickup x k))=state p x (k+1) := by
  by_cases l : k%2=0
  · obtain ⟨j,rfl⟩ : ∃j,k=2*j := ⟨k/2,by omega⟩
    rw [even,odd]
    exact (by decide +kernel : ∀a b,advance (before a) b=after a) _ _
  obtain ⟨j,rfl⟩ : ∃j,k=2*j+1 := ⟨k/2,by omega⟩
  rw [odd,show 2*j+1+1=2*(j+1) by omega,even,seen,hit]
  exact (by decide +kernel : ∀a b,advance (after a) b=before (a || b)) _ _

theorem occurred (p : Program) (x : Row) (j : Nat) :
    seen p x j=true ↔ ∃i,i<j ∧ hit p x i=true := by
  induction j with
  | zero => simp [seen]
  | succ j ih =>
    rw [seen,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,l,u⟩|u)
      · exact ⟨i,by omega,u⟩
      exact ⟨j,by omega,u⟩
    rintro ⟨i,l,u⟩
    by_cases z : i=j
    · exact .inr (z ▸ u)
    exact .inl ⟨i,by omega,u⟩

theorem signal (p : Program) (x : Row) (k : Nat) :
    event p x k=true ↔ ∃j,k=2*j+1 ∧ ∃i,i<j ∧ hit p x i=true := by
  constructor
  · intro e
    by_cases l : k%2=0
    · rw [event,state,if_pos l] at e
      cases q : seen p x (k/2) <;> rw [q] at e <;> contradiction
    refine ⟨k/2,by omega,(occurred _ _ _).mp ?_⟩
    rw [event,state,if_neg l] at e
    cases q : seen p x (k/2) <;> rw [q] at e <;> first | rfl | contradiction
  rintro ⟨j,rfl,q⟩
  rw [event,odd,(occurred p x j).mpr q]
  rfl

theorem round (h : atSlot p x k) :
    Write.Round (run x (524288*k)) (supply p (k+1))
      (Bell.packet (state p x (k+1))) (event p x k) := by
  rw [←law,pickup,run_add]
  exact cycle _ (i:=state p x k) ⟨h.base.trans (controller.assembled p k),h.data⟩

theorem runs (h : initial p x) (k : Nat) : atSlot p x k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [atSlot,Nat.mul_succ,run_add]
    exact (round ih).next

theorem built (h : Controller.Repeats p n r) (u : List Bool) :
    (install p n r).row u=controller.row p (Bell.packet 3) u :=
  controller.built h (fun k => (runs (p:=p) (controller.seed p (Bell.packet 3) []) k).base) u

theorem seed (h : Controller.Repeats p n r) (u : List Bool) :
    initial p ((install p n r).row u) := by
  rw [built h]
  exact controller.seed p _ _

theorem east (h : Controller.Repeats p n r) (u : List Bool) (i : Int) (l : 8≤i) :
    (install p n r).row u i=u[(i-8).toNat]?.getD false := by
  rw [built h,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem contact (h : initial p x) (k : Nat) :
    run x (524288*k+69556) (-8)=event p x k := by
  rw [run_add]
  exact (round (runs h k)).contact

theorem pulse (h : initial p x) (t : Nat) :
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ event p x k=true := by
  have a : Window.Tracks x (event p x) := by
    intro k;rw [run_add];exact (round (runs h k)).window
  have z : Sparse.Tracks x (event p x) := by
    intro k;rw [run_add];exact (round (runs h k)).sparse
  rw [Sparse.equivalent z a,Window.equivalent a,Window.allTicks a]

theorem plate (h : initial p x) (t : Nat) :
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ event p x k=true := by
  refine Plate.exactTimes (pulse h) ?_ t
  intro k e
  have a := round (runs h k)
  rw [run_add,run_add]
  exact ⟨a.ready e,a.contact.trans e⟩

theorem exact (h : initial p x) (t : Nat) :
    Plate.alarm.fires (run x t) ↔ ∃j,t=1048576*j+593825 ∧ ∃i,i<j ∧ hit p x i=true := by
  rw [plate h]
  simp only [signal]
  constructor
  · rintro ⟨_,l,j,rfl,e⟩
    exact ⟨j,by omega,e⟩
  rintro ⟨j,l,e⟩
  exact ⟨2*j+1,by omega,j,rfl,e⟩

theorem listener (h : initial p x) (t : Nat) :
    (∃v,t≤v ∧ Plate.alarm.fires (run x v)) ↔ ∃i,hit p x i=true := by
  constructor
  · rintro ⟨v,_,a⟩
    obtain ⟨_,_,i,_,b⟩ := (exact h v).mp a
    exact ⟨i,b⟩
  rintro ⟨i,e⟩
  exact ⟨1048576*(i+t+1)+593825,by omega,(exact h _).mpr ⟨_,rfl,i,by omega,e⟩⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
