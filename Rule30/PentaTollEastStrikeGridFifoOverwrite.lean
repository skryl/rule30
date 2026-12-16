import Rule30.PentaTollEastStrikeGridFifoWrite

/-! The recurrent write port. Both a programmable stream of bits and
a stream of live pickups are available. Releasing a written zero can
stop the queue. Every sample is on the installed, unedited orbit. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Write
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

def data (p : List Bool) (g : Program) (x : Row) (j : Nat) :=
  value (g (2*j)) (pickup x (p.length+2*j))
def retained (p : List Bool) (g : Program) (x : Row) : Nat → Bool
  | 0 => p.any id
  | j+1 => retained p g x j && (data p g x j || (g (2*j+1)).1)
def single (q v : Bool) : StrikePort.Digit := if q then Closed.initial v else 2

theorem store (a : Op) (q b : Bool) : advance a (pair q) b=single q (value a b) :=
  by rcases a with ⟨r,l,h⟩;decide +revert +kernel

theorem restore (a : Op) (q v b : Bool) : advance a (single q v) b=pair (q && (v || a.1)) :=
  by rcases a with ⟨r,l,h⟩;decide +revert +kernel

theorem alternating (p : List Bool) (g : Program) (x : Row) (j : Nat) :
    progress p g x (2*j)=pair (retained p g x j) ∧
    progress p g x (2*j+1)=single (retained p g x j) (data p g x j) := by
  induction j with
  | zero => exact ⟨rfl,store _ _ _⟩
  | succ j ih =>
    have a : progress p g x (2*(j+1))=pair (retained p g x (j+1)) := by
      rw [show 2*(j+1)=2*j+1+1 by omega,progress,ih.2,restore,retained]
    exact ⟨a,by rw [progress,a,store];rfl⟩

theorem cells (p : List Bool) (g : Program) (x : Row) (j : Nat) :
    queue p g x (p.length+2*j)=(if retained p g x j then [true,true] else []) ∧
    queue p g x (p.length+2*j+1)=(if retained p g x j then [data p g x j] else []) := by
  rw [Nat.add_assoc,after,after,(alternating _ _ _ _).1,(alternating _ _ _ _).2]
  cases retained p g x j <;> cases data p g x j <;> exact ⟨rfl,rfl⟩

theorem done (p : List Bool) (g : Program) (x : Row) (d : Nat) :
    queue p g x (p.length+d)=[] ↔ retained p g x (d/2)=false := by
  have h := cells p g x (d/2)
  by_cases l : d%2=0
  · rw [show p.length+d=p.length+2*(d/2) by omega,h.1]
    cases retained p g x (d/2) <;> simp
  rw [show p.length+d=p.length+2*(d/2)+1 by omega,h.2]
  cases retained p g x (d/2) <;> simp

variable {g : Program} {n r : Nat}

theorem report (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) (t : Nat) :
    let x := (install p g n r).row u
    Plate.alarm.fires (run x t) ↔
      ∃d,t=524288*(p.length+d)+69537 ∧ retained p g x (d/2)=false := by
  dsimp only
  have a := exactTimes p h u t
  dsimp only at a
  rw [a]
  constructor
  · rintro ⟨k,c,e⟩
    by_cases l : k<p.length
    · rw [queue,if_pos l,Append.before l] at e
      contradiction
    exact ⟨k-p.length,by omega,(done _ _ _ _).mp (by rwa [show p.length+(k-p.length)=k by omega])⟩
  rintro ⟨d,c,e⟩
  exact ⟨_,c,(done _ _ _ d).mpr e⟩

/-- Site 7 stores the selected bit for the next command. Site 5
distinguishes a real written zero from no write. -/
theorem readback (p : List Bool) (h : Controller.Repeats g n r) (u : List Bool) (j : Nat) :
    let x := (install p g n r).row u
    let y := run x (524288*(p.length+2*j+1))
    y 5=retained p g x j ∧ y 7=(retained p g x j && data p g x j) := by
  dsimp only
  have a := runs (seed p h u) (p.length+2*j+1)
  rw [state,if_neg (by omega),show p.length+2*j+1-p.length=2*j+1 by omega,
    (alternating _ _ _ _).2] at a
  have e : ∀q v,let b := Two.Feedback.Five.packet (Closed.packet (single q v))
      b.testBit 5=q ∧ b.testBit 7=(q && v) := by decide +kernel
  exact ⟨(Stem.sample a 5 (by decide)).trans (e _ _).1,(Stem.sample a 7 (by decide)).trans (e _ _).2⟩

theorem difference (p u : List Bool) (h : Controller.Repeats g n r) (j : Int) :
    (install (false::p) g n r).row u j≠(install (true::p) g n r).row u j ↔ j=7 := by
  have e : input (true::p) g=input (false::p) g := by funext k;simp [input]
  rw [built _ h,built _ h,Append.packet,Append.packet,e,Controller.row,Controller.row]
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

def script (w : List Bool) (i : Nat) : Op :=
  (true,match w[i/2]? with | some b => (b,b) | none => Admission.allow)

theorem scripted (w : List Bool) : Controller.Repeats (script w) (2*w.length) 1 := by
  refine ⟨by decide,?_⟩
  intro i l
  rw [script,script,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem live (p w : List Bool) (x : Row) (j : Nat) : retained p (script w) x j=p.any id := by
  induction j with
  | zero => rfl
  | succ j ih => rw [retained,ih];simp [script]

theorem selected (p w : List Bool) (x : Row) (j : Nat) :
    data p (script w) x j=w[j]?.getD (pickup x (p.length+2*j)) := by
  rw [data,script,Nat.mul_div_cancel_left _ (by decide)]
  cases w[j]? <;> cases pickup x (p.length+2*j) <;> rfl

/-- For every binary payload the written symbols are present in
order, followed indefinitely by live values from site 168. -/
theorem writes (p w u : List Bool) (j : Nat) :
    let x := (install p (script w) (2*w.length) 1).row u
    let y := run x (524288*(p.length+2*j+1))
    y 5=p.any id ∧ y 7=(p.any id && w[j]?.getD (run x (524288*(p.length+2*j)+69108) 168)) := by
  have a := readback p (scripted w) u j
  dsimp only at a
  rw [live,selected] at a
  exact a

theorem scriptedReport (p w u : List Bool) (t : Nat) :
    let x := (install p (script w) (2*w.length) 1).row u
    Plate.alarm.fires (run x t) ↔ p.any id=false ∧ ∃d,t=524288*(p.length+d)+69537 := by
  dsimp only
  have a := report p (scripted w) u t
  dsimp only at a
  rw [a]
  simp only [live]
  constructor
  · rintro ⟨d,c,e⟩
    exact ⟨e,d,c⟩
  rintro ⟨e,d,c⟩
  exact ⟨d,c,e⟩

def consume : Program := fun _ => (false,Admission.allow)

theorem constant : Controller.Repeats consume 0 1 := ⟨by decide,fun _ _ => rfl⟩

theorem stops (p : List Bool) (x : Row) (j : Nat) :
    retained p consume x j=false ↔ p.any id=false ∨ ∃i,i<j ∧ pickup x (p.length+2*i)=false := by
  induction j with
  | zero => simp [retained]
  | succ j ih =>
    have v : data p consume x j=pickup x (p.length+2*j) := by
      rw [data]
      cases pickup x (p.length+2*j) <;> rfl
    rw [retained,v,Bool.and_eq_false_iff,ih,show (consume (2*j+1)).1=false by rfl,Bool.or_false]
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

/-- The written zero still occupies a slot. The alarm cannot start
until that singleton has itself been removed. -/
theorem strict (p u : List Bool) (t : Nat) :
    let x := (install p consume 0 1).row u
    Plate.alarm.fires (run x t) ↔ ∃d,t=524288*(p.length+d)+69537 ∧
      (p.any id=false ∨ ∃i,2*i+2≤d ∧ pickup x (p.length+2*i)=false) := by
  dsimp only
  have a := report p constant u t
  dsimp only at a
  rw [a]
  simp only [stops,show ∀i d : Nat,i<d/2 ↔ 2*i+2≤d by intros;omega]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Write
