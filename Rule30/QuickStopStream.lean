import Rule30.QuickStopRound

/-! One initial western half-line installs every trial. No
replacement or input occurs on the subsequent Rule 30 orbit.
At this stage the trial stream may be infinite. -/
namespace Rule30.Quick.Stop
open Decade (Pair Rail push pairs pull rewind packed)

abbrev Stream := Nat → Bool

def schedule (p : Stream) (t : Nat) := drive (p (t/11)) (t%11)

def columnsAt (p : Stream) : Nat → Nat → Pair
  | 0,t => schedule p t
  | i+1,t => push (columnsAt p i (t+1)).1 (columnsAt p i t)

def ground (p : Stream) (t : Nat) : Rail := fun i => (columnsAt p i t).1

theorem reverse (p : Stream) (t : Nat) :
    pull (ground p (t+1)) (schedule p t)=ground p t := by
  have e (i : Nat) : pairs (ground p (t+1)) (schedule p t) i=columnsAt p i t := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,ih,columnsAt];rfl
  funext i
  exact congrArg Prod.fst (e i)

theorem cycle (p : Stream) (k : Nat) :
    feed (p k) (ground p (11*(k+1)))=ground p (11*k) := by
  have e (j : Nat) (l : j≤11) :
      rewind (ground p (11*(k+1))) (drive (p k)) (11-j) j=ground p (11*k+(11-j)) := by
    induction j with
    | zero => rw [rewind,show 11*k+(11-0)=11*(k+1) by omega]
    | succ j ih =>
      rw [rewind,show 11-(j+1)+1=11-j by omega,ih (by omega),
        show 11*k+(11-j)=11*k+(11-(j+1))+1 by omega]
      have q : schedule p (11*k+(11-(j+1)))=drive (p k) (11-(j+1)) := by
        unfold schedule
        rw [show (11*k+(11-(j+1)))/11=k by omega,show (11*k+(11-(j+1)))%11=11-(j+1) by omega]
      rw [←q,reverse]
  exact e 11 (by omega)

def memory (p : Stream) : Nat → Bool
  | 0 => false
  | k+1 => memory p k || p k

theorem stored (p : Stream) (k : Nat) :
    memory p k=true ↔ ∃ j,j<k ∧ p j=true := by
  induction k with
  | zero => simp [memory]
  | succ k ih =>
    rw [memory,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,e,v⟩|h)
      · exact ⟨j,by omega,v⟩
      exact ⟨k,by omega,h⟩
    rintro ⟨j,e,v⟩
    rcases Nat.eq_or_lt_of_le (by omega : j≤k) with a|a
    · exact Or.inr (a ▸ v)
    exact Or.inl ⟨j,a,v⟩

def Installed (p : Stream) := State (ground p 0) false

def initial (p : Stream) := packed (ground p 0) seed

theorem installed (p : Stream) : Installed p (initial p) :=
  pack _ (by decide) (entrance (by decide))

variable {p : Stream} {x : Row}

theorem Installed.aligned (h : Installed p x) (k : Nat) :
    State (ground p (11*k)) (memory p k) (run x (11*k)) := by
  induction k with
  | zero => rw [Nat.mul_zero];exact h
  | succ k ih =>
    rw [←cycle] at ih
    rw [show run x (11*(k+1))=run (run x (11*k)) 11 by rw [←run_add,Nat.mul_succ]]
    exact (execute ih).1

theorem Installed.shows (h : Installed p x) (k : Nat) :
    Shows (memory p k) (p k) (run x (11*k)) := by
  have e := h.aligned k
  rw [←cycle] at e
  exact (execute e).2

theorem Installed.pin (h : Installed p x) (k t : Nat) (l : t<11) :
    run x (11*k+t) 0=(drive (p k) t).1 := by
  rw [run_add]
  exact (h.shows k _ l).1

theorem Installed.read (h : Installed p x) (k t i : Nat) (l : t<11) (a : i<3)
    (v : known (memory p k) t i) :
    run x (11*k+t) (1+↑i)=(trace (memory p k) (p k) i).testBit t := by
  rw [run_add]
  exact (h.shows k _ l).2 i a v

theorem Installed.operand (h : Installed p x) (k : Nat) :
    run x (11*k+3) 0=p k := by
  rw [h.pin _ _ (by decide)];cases p k <;> decide

theorem Installed.register (h : Installed p x) (k : Nat) :
    run x (11*k+8) 1=(!memory p k) := by
  have e := h.read k 8 0 (by decide) (by decide) (Or.inr (Or.inl (by decide)))
  rw [show (1:Int)=1+↑(0:Nat) by decide,e]
  cases memory p k <;> cases p k <;> decide

theorem Installed.decision (h : Installed p x) (k : Nat) :
    run x (11*k+6) 3=(memory p k == p k) := by
  have e := h.read k 6 2 (by decide) (by decide) (Or.inr (Or.inr (by decide)))
  rw [show (3:Int)=1+↑(2:Nat) by decide,e]
  cases memory p k <;> cases p k <;> decide

end Rule30.Quick.Stop
