import Rule30.ForwardLoomSelvedge

/-! An arbitrary finite prefix. The padding is independent of all
instructions and all inputs. No more than twenty quiet instructions
and four spins suffice to restore one common phase of the stock. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase Held)
open HiddenTile.Holly.Home.Nine

def clocks (n : Nat) : Nat :=
  let r := (n+96)%101
  if r=0 then 0 else if r≤17 then 4 else if r≤38 then 3
    else if r≤59 then 2 else if r≤80 then 1 else 0
def pad (n : Nat) : Nat := (101-21*clocks n-(n+96)%101)%101
def count (n : Nat) := n+pad n
def endTime (n : Nat) := period*count n+duration (clocks n)
def quiet (f : Feed) (n : Nat) : Feed := fun k => if k<n then f k else opcode 0

theorem padding (n : Nat) :
    clocks n≤4 ∧ pad n≤20 ∧ (54*count n+23*clocks n)%101=68 := by
  unfold count pad clocks
  dsimp
  split <;> repeat' first | omega | split

def roll (f : Feed) (c j : Nat) : Nat → Row
  | 0 => finish c
  | k+1 => turn (f j) (roll f c (j+1) k)

def Ready (x : Row) (f : Feed) (i : Phase) (n : Nat) :=
  Held x (roll (quiet f n) (clocks n) 0 (count n)) i

def board (f : Feed) (i : Phase) (n : Nat) :=
  place (roll (quiet f n) (clocks n) 0 (count n)) i

theorem initial (f : Feed) (i : Phase) (n : Nat) : Ready (board f i n) f i n := placed _ _

theorem fits (n : Nat) : n≤count n := by unfold count;omega

theorem kept (f : Feed) (i : Phase) (n k : Nat) (l : k≤n) :
    state (quiet f n) 0 i k=state f 0 i k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,state,ih (by omega),quiet,Nat.zero_add,if_pos (by omega)]

variable {x y : Row} {f : Feed} {i a : Phase} {k n : Nat}

theorem Ready.atTick (g : Ready x f i n) (k : Nat) (l : k≤count n) :
    Held (orbit x k) (roll (quiet f n) (clocks n) k (count n-k))
      (state (quiet f n) 0 i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    have h := ih (by omega)
    rw [show count n-k=count n-(k+1)+1 by omega,roll] at h
    rw [state,Nat.zero_add,orbit,Nat.mul_succ,run_add]
    exact returned h

theorem Ready.working (g : Ready x f i n) (k : Nat) (l : k<count n) :
    ∃y,Held (orbit x k) (turn (quiet f n k) y) (state (quiet f n) 0 i k) := by
  have h := g.atTick k (by omega)
  rw [show count n-k=count n-(k+1)+1 by omega,roll] at h
  exact ⟨_,h⟩

theorem Ready.turn (g : Ready x f i n) (k : Nat) (l : k<n) :
    ∃y,Held (orbit x k) (HiddenTile.Holly.Home.Nine.turn (f k) y) (state f 0 i k) := by
  have h := g.working k (by have := fits n;omega)
  rwa [kept _ _ _ _ (by omega),quiet,if_pos l] at h

theorem Ready.stored (g : Ready x f i n) (k : Nat) (l : k≤n) (j : Phase) :
    shows (orbit x k) j ↔ j=state f 0 i k := by
  have h := g.atTick k (Nat.le_trans l (fits n))
  rw [observed h,kept _ _ _ _ l]

theorem Ready.end (g : Ready x f i n) :
    Safe (orbit x (count n)) (clocks n) (state (quiet f n) 0 i (count n)) := by
  have h := g.atTick (count n) (Nat.le_refl _)
  rw [Nat.sub_self,roll] at h
  exact ⟨(padding n).1,h⟩

theorem Ready.blank (g : Ready x f i n) (k : Nat) (l : k≤count n) (u : Fin 10) :
    run x (period*k+(700+u.val)) sensor=false := by
  rw [run_add]
  by_cases e : k=count n
  · subst k
    exact g.end.blank _ (by omega) (by omega)
  obtain ⟨_,h⟩ := g.working k (by omega)
  exact HiddenTile.Holly.Home.Nine.blank h _ (by omega) (by omega)

theorem Ready.hears (g : Ready x f i n) (k t : Nat) (q : k<count n) (l : t≤9500) :
    run x (anchor k+t) sensor=heard (quiet f n k) (state (quiet f n) 0 i k) t := by
  rw [anchor,Nat.add_assoc,run_add]
  obtain ⟨_,h⟩ := g.working k q
  exact listen h _ l

theorem Ready.quiet (g : Ready x f i n) (t : Nat) :
    run x (anchor (count n)+t) sensor=rhythm (clocks n) t := by
  rw [anchor,Nat.add_assoc,run_add]
  exact g.end.permanent t

end Rule30.ForwardLoom.Selvedge
