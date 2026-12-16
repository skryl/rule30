import Rule30.PentaTollEastStrikeGridFifoBlock
import Rule30.TrackLyricLeap

/-! Physical readback and the exact stopping law for block writes.
A low sample still travels through every intervening head before
the stationary detector or the one-cell path can report. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

variable {p w : List Bool} {g : Gate} {x : Row} {k i j : Nat}

theorem head (p w : List Bool) (g : Gate) (x : Row) (k : Nat) :
    (Two.Feedback.Five.packet (state p w g x k)).testBit 7=(queue p w g x k).headD false := by
  by_cases l : k<p.length
  · rw [state,queue,if_pos l,if_pos l,Append.head]
  obtain ⟨j,i,rfl,d⟩ := decompose w (show p.length≤k by omega)
  have a := current p g x j d
  rw [a.1,a.2.1]
  cases i with
  | zero => rw [frame,body];cases live p w g x j <;> rfl
  | succ i =>
    rw [frame,body]
    by_cases u : i<w.length
    · rw [List.getElem?_eq_getElem u,List.drop_eq_getElem_cons u]
      rcases held p w g x j with _|(_|_) <;> cases w[i] <;> rfl
    rw [List.getElem?_eq_none (by omega),List.drop_eq_nil_of_le (by omega)]
    rcases held p w g x j with _|(_|_) <;> rfl

theorem register (p w : List Bool) (g : Gate) (u : List Bool) (k : Nat) :
    let x := (install p w g).row u
    run x (524288*k) 7=(queue p w g x k).headD false :=
  (Stem.sample (runs (seed p w g u) k) 7 (by decide)).trans (head _ _ _ _ _)

theorem retain (p : List Bool) (g : Gate) (u : List Bool) (j : Nat) (l : i<w.length) :
    let x := (install p w g).row u
    let y := run x (524288*(start p w j+i+1))
    occupied y=live p w g x j ∧ y 7=(live p w g x j && w[i]) ∧
      (live p w g x j=true → y 3=read p w g x j) := by
  dsimp only
  have d := runs (seed p w g u) (start p w j+i+1)
  rw [Nat.add_assoc,(current p g _ j (show i+1<span w by unfold span;omega)).1,
    frame,List.getElem?_eq_getElem l] at d
  obtain ⟨a,b,c⟩ := observe _ _ d
  have eq : ∀x,(held p w g x j).isSome=live p w g x j := by
    intro x
    rw [held,select]
    cases live p w g x j <;> rfl
  rw [eq] at a b
  rw [Nat.add_assoc]
  exact ⟨a,b,fun h => c _ (by rw [held,select,h];rfl)⟩

theorem trailing (p w : List Bool) (g : Gate) (u : List Bool) (j : Nat) :
    let x := (install p w g).row u
    let y := run x (524288*(start p w j+w.length+1))
    y 5=live p w g x j ∧ y 7=live p w g x (j+1) := by
  dsimp only
  have d := runs (seed p w g u) (start p w j+w.length+1)
  rw [Nat.add_assoc,(current p g _ j (show w.length+1<span w by unfold span;omega)).1,
    frame,List.getElem?_eq_none (by omega)] at d
  rw [Nat.add_assoc,live]
  refine ⟨(Stem.sample d 5 (by decide)).trans ?_,(Stem.sample d 7 (by decide)).trans ?_⟩
  all_goals
    simp only [held,select,read]
    cases live p w g ((install p w g).row u) j <;>
      cases Admission.apply g (pickup ((install p w g).row u) (start p w j)) <;> rfl

theorem lost (p w : List Bool) (g : Gate) (x : Row) (j : Nat) :
    live p w g x j=false ↔ p.any id=false ∨ ∃i,i<j ∧ read p w g x i=false := by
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

theorem drained (p w : List Bool) (g : Gate) (x : Row) (k : Nat) :
    queue p w g x k=[] ↔ p.length≤k ∧
      (p.any id=false ∨ ∃i,start p w (i+1)≤k ∧ read p w g x i=false) := by
  by_cases l : k<p.length
  · rw [queue,if_pos l,Append.before l]
    simp [show ¬p.length≤k by omega]
  have eq (i : Nat) : i<index p w k ↔ start p w (i+1)≤k := by
    rw [index,show ∀n : Nat,i<n ↔ i+1≤n by intro n;omega,
      Nat.le_div_iff_mul_le (by unfold span;omega),Nat.mul_comm,start]
    omega
  rw [←empty,event,if_neg l,Bool.not_eq_true',lost]
  simp only [eq,show p.length≤k by omega,true_and]

theorem strict (p w : List Bool) (g : Gate) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ p.length≤k ∧
      (p.any id=false ∨ ∃i,start p w (i+1)≤k ∧ read p w g x i=false) := by
  have a := exactTimes p w g u t
  dsimp only at a ⊢
  rw [a]
  simp only [drained]

theorem leap (p w : List Bool) (g : Gate) (t : Nat) :
    let x := (install p w g).row []
    run x t (TrackLyric.Leap.site t)=true ↔ ∃k,t=524288*k+69556 ∧ queue p w g x k=[] := by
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

theorem difference (p w : List Bool) (g : Gate) (u : List Bool) (j : Int) :
    (install (false::p) w g).row u j≠(install (true::p) w g).row u j ↔ j=7 := by
  have e : plan (true::p) w g=plan (false::p) w g := by funext k;simp [plan,offset]
  rw [built,built,Append.packet,Append.packet,e,Controller.row,Controller.row]
  by_cases l : j<0
  · simp [l,show j≠7 by omega]
  by_cases d : j<8
  · rw [if_neg l,if_neg l,if_pos d,if_pos d]
    have a : ∀i : Fin 8,
        ((Two.Feedback.Five.packet (Stem.packet false false)).testBit i.val≠
         (Two.Feedback.Five.packet (Stem.packet true false)).testBit i.val ↔ i.val=7) :=
      by decide +kernel
    exact (a ⟨j.toNat,by omega⟩).trans (by change j.toNat=7 ↔ j=7;omega)
  simp [l,d,show j≠7 by omega]

/-- Any nonempty prescribed word, splitting off its last bit. -/
theorem writes (p w : List Bool) (b : Bool) (u : List Bool) (a : p.any id=true) (l : i≤w.length) :
    let x := (install p w (b,b)).row u
    queue p w (b,b) x (p.length+i+1)=w.drop i++[b] ∧
    run x (524288*(p.length+i+1)) 7=(w.drop i++[b]).headD false := by
  dsimp only
  let x := (install p w (b,b)).row u
  have h : live p w (b,b) x 0=true := a
  have d := pending p (b,b) x 0 h l
  have v : read p w (b,b) x 0=b := by
    rw [read,Admission.apply]
    split <;> rfl
  rw [v,show start p w 0=p.length by simp [start]] at d
  exact ⟨d,(register p w (b,b) u _).trans (congrArg (fun z => z.headD false) d)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
