import Rule30.PentaTollEastStrikeGridFifoDualLaw

/-! Two held live answers on an unedited, recurring Rule 30 orbit.
A two-input truth table reduces the pair to a singleton.
A low answer drains the queue. A high restores the trigger pair. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
open Two.Feedback.Five (Held)
open Block (Bit)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 650

variable {x y : Row} {p w : List Bool} {g : Policy} {k i j : Nat}

theorem forward (p w : List Bool) (j : Nat) :
    start p w (j+1)=start p w j+(w.length+5) := by
  rw [←width]
  exact Block.forward p (pad w) j

theorem cycle (p w : List Bool) (g : Policy) (k : Nat)
    (h : Held (run x (524288*k)) (stage (plan p w g k) y) (state p w g x k)) :
    Write.Round (run x (524288*k)) y (state p w g x (k+1)) (event p w g x k) := by
  by_cases l : k<p.length
  · rw [plan,if_pos l,stage,Block.stage,state,if_pos l,Append.state,dif_pos l] at h
    rw [before w g x (show k+1≤p.length by omega),Append.next l,event,if_pos l]
    have d := (Append.preliminary _ _ _ h).1
    exact ⟨d.contact,d.window,d.sparse,by simp,d.next⟩
  obtain ⟨j,i,e,u⟩ := Block.decompose (pad w) (show p.length≤k by omega)
  change k=start p w j+i at e
  change i<span w at u
  subst k
  have a := current p g x j u
  rw [a.2.1,a.1] at h
  rw [a.2.2,Nat.add_assoc]
  by_cases d : i<w.length+4
  · rw [(current p g x j (show i+1<span w by rw [width];omega)).1]
    by_cases z : i≤w.length
    · exact writeStep h z
    exact chooseStep h (by omega) d
  rw [width] at u
  have z : i=w.length+4 := by omega
  subst i
  rw [schedule,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    stage,Block.stage,frame,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at h
  rw [←forward,initial,←(valid _ _ _ _ _).2.2.1,←(valid _ _ _ _ _).2.2.2]
  exact Block.renew _ h

theorem slot (h : Held (run x (524288*k)) (supply p w g k) (state p w g x k)) :
    Write.Round (run x (524288*k)) (supply p w g (k+1))
      (state p w g x (k+1)) (event p w g x k) :=
  cycle p w g k ⟨h.base.trans (controller.assembled (plan p w g) k),h.data⟩

theorem runs (h : Held x (supply p w g 0) (Append.state p 0)) (k : Nat) :
    Held (run x (524288*k)) (supply p w g k) (state p w g x k) := by
  induction k with
  | zero => rw [before w g x (Nat.zero_le p.length)];exact h
  | succ k ih =>
    have a := (slot ih).next
    rw [Nat.mul_succ,run_add]
    exact a

theorem built (p w : List Bool) (g : Policy) (u : List Bool) :
    (install p w g).row u=controller.row (plan p w g) (Append.state p 0) u :=
  controller.built (repeats p w g)
    (fun k => (runs (p:=p) (w:=w) (g:=g) (controller.seed (plan p w g) (Append.state p 0) []) k).base) u

theorem seed (p w : List Bool) (g : Policy) (u : List Bool) :
    Held ((install p w g).row u) (supply p w g 0) (Append.state p 0) := by
  rw [built]
  exact controller.seed _ _ _

theorem east (p w : List Bool) (g : Policy) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p w g).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem pin (p w : List Bool) (g : Policy) (u : List Bool) (k : Nat) :
    let x := (install p w g).row u
    run x (524288*k+69556) (-8)=event p w g x k := by
  dsimp only
  rw [run_add,(slot (runs (seed p w g u) k)).contact]

theorem pulse (p w : List Bool) (g : Policy) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ event p w g x k=true := by
  dsimp only
  let x := (install p w g).row u
  have a : Window.Tracks x (event p w g x) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p w g u) k)).window
  have b : Sparse.Tracks x (event p w g x) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p w g u) k)).sparse
  rw [Sparse.equivalent b a,Window.equivalent a,Window.allTicks a]

theorem exactTimes (p w : List Bool) (g : Policy) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ event p w g x k=true := by
  refine Plate.exactTimes (pulse p w g u) ?_ t
  intro k e
  have a := slot (runs (seed p w g u) k)
  rw [run_add,run_add]
  exact ⟨a.ready e,a.contact.trans e⟩

theorem lost (p w : List Bool) (g : Policy) (x : Row) (j : Nat) :
    live p w g x j=false ↔ p.any id=false ∨ ∃i,i<j ∧ answer p w g x i=false := by
  induction j with
  | zero => simp [live]
  | succ j ih =>
    rw [live,Bool.and_eq_false_iff,ih]
    constructor
    · rintro ((a|⟨i,l,d⟩)|d)
      · exact Or.inl a
      · exact Or.inr ⟨i,by omega,d⟩
      exact Or.inr ⟨j,by omega,d⟩
    rintro (a|⟨i,l,d⟩)
    · exact Or.inl (Or.inl a)
    by_cases e : i=j
    · subst i;exact Or.inr d
    exact Or.inl (Or.inr ⟨i,by omega,d⟩)

theorem drained (p w : List Bool) (g : Policy) (x : Row) (k : Nat) :
    event p w g x k=true ↔ p.length≤k ∧
      (p.any id=false ∨ ∃i,start p w (i+1)≤k ∧ answer p w g x i=false) := by
  by_cases l : k<p.length
  · simp [event,l,show ¬p.length≤k by omega]
  have eq (i : Nat) : i<index p w k ↔ start p w (i+1)≤k := by
    rw [index,Block.index,show ∀n : Nat,i<n ↔ i+1≤n by intro n;omega,
      Nat.le_div_iff_mul_le (by unfold Block.span;omega),Nat.mul_comm,start,Block.start]
    omega
  rw [event,if_neg l,Bool.not_eq_true',lost]
  simp only [eq,show p.length≤k by omega,true_and]

theorem strict (p w : List Bool) (g : Policy) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ p.length≤k ∧
      (p.any id=false ∨ ∃i,start p w (i+1)≤k ∧ answer p w g x i=false) := by
  have a := exactTimes p w g u t
  dsimp only at a ⊢
  rw [a]
  simp only [drained]

theorem leap (p w : List Bool) (g : Policy) (t : Nat) :
    let x := (install p w g).row []
    run x t (TrackLyric.Leap.site t)=true ↔ ∃k,t=524288*k+69556 ∧ event p w g x k=true := by
  have e : TrackLyric.Leap.clear ((install p w g).row []) 8 := by
    intro j l
    rw [east _ _ _ _ _ l]
    simp
  dsimp only
  rw [TrackLyric.Leap.pin e]
  apply exists_congr
  intro k
  have a := pin p w g [] k
  dsimp only at a
  rw [←run_add,a]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
