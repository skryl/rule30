import Rule30.PentaTollEastStrikeGridFifoCadenceIdle

/-! A second predetermined one-site path on the same board. Isolated
data samples have residues 3 and 5 modulo seven. Consecutive highs
are exactly the clock marks, even at the very first tick. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1300

def mark (r : Nat) := 3670016*2^r
def starts (t : Nat) := decide (t=mark ((t/3670016).log2))

def site (t : Nat) : Int :=
  if t%7=3 then Reader.site t
  else if t%7=5 then axis t+↑t
  else if starts t || ((t%7==1) && starts (t-1)) then 1
  else idle t

def trace (x : Row) (t : Nat) := run x t (site t)

theorem phase (r : Nat) : mark r%7=0 := by unfold mark;omega

theorem startsAt (r : Nat) : starts (mark r)=true := by
  rw [starts,decide_eq_true_eq]
  have a : mark r/3670016=2^r := Nat.mul_div_cancel_left _ (by decide)
  have b : (2^r:Nat).log2=r := by
    have := logarithm (show 0<2^r by exact Nat.pow_pos (by decide))
    rw [Nat.add_zero] at this
    exact this
  rw [a,b]

theorem exactMark (t : Nat) : starts t=true ↔ ∃r,t=mark r := by
  constructor
  · intro a
    exact ⟨_,of_decide_eq_true a⟩
  rintro ⟨r,rfl⟩
  exact startsAt _

variable {x : Row}

theorem high (h : initial gate x) (t : Nat) (l : trace x t=true) :
    t%7=3 ∨ t%7=5 ∨ t%7=1 ∨ starts t=true := by
  rw [trace,site] at l
  split at l
  · exact .inl ‹_›
  split at l
  · exact .inr (.inl ‹_›)
  split at l
  · rename_i a
    rw [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at a
    exact .inr (.inr (a.elim Or.inr (fun y => Or.inl y.1)))
  rw [quiet h] at l
  contradiction

theorem double (h : initial gate x) (t : Nat) :
    (trace x t=true ∧ trace x (t+1)=true) ↔ ∃r,t=mark r := by
  constructor
  · rintro ⟨a,b⟩
    have s := high h t a
    have q := high h (t+1) b
    have y : (t+1)%7=3 ∨ (t+1)%7=5 ∨ (t+1)%7=1 ∨ (t+1)%7=0 := by
      rcases q with q|q|q|q
      · exact .inl q
      · exact .inr (.inl q)
      · exact .inr (.inr (.inl q))
      obtain ⟨r,e⟩ := (exactMark _).mp q
      exact .inr (.inr (.inr (by rw [e,phase])))
    exact (exactMark _).mp (s.resolve_left (by omega) |>.resolve_left (by omega)
      |>.resolve_left (by omega))
  rintro ⟨r,rfl⟩
  have a := phase r
  have b : site (mark r)=1 := by
    simp [site,a,startsAt]
  have c : site (mark r+1)=1 := by
    simp [site,show (mark r+1)%7=1 by omega,startsAt]
  rw [trace,trace,b,c,show mark r=524288*(7*2^r) by unfold mark;omega]
  exact pair h _

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def recording := trace (machine p s).x

theorem installed : initial gate (machine p s).x := by
  dsimp only [machine,Overlay.packedBoard,Overlay.mounted]
  exact seed fixed _

theorem flagRead (t : Nat) (r : t%7=3) :
    recording p s t=Reader.recording p s t := by
  rw [recording,trace,site,if_pos r]
  rfl

theorem archive : Archive (recording p s) (Reader.recording p s) lookup := by
  constructor
  · intro cut
    obtain ⟨i,b,r,l⟩ := lateLow p s cut
    exact ⟨i,b,r,(flagRead p s _ r).trans l⟩
  intro cut i t r l
  rw [flagRead _ _ _ r] at l
  let j := Reader.site t-t
  obtain ⟨b,k,o,g⟩ := route j (budget i j) t cut
  refine ⟨b,?_⟩
  change trace (machine p s).x (date j (budget i j) t cut)=_
  rw [trace,site,if_neg (by omega),if_pos k,o]
  exact replay p s l (by unfold j;omega) g

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
