import Rule30.DoubleRelayBobbinCross

/-! Each round takes two full generations of the literal binary
program. Its intermediate and final program phases are precisely the
two parity transfers. All clocks count individual tag commands. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line)
open Code (pass cycle plus)
set_option Elab.async false

structure State where
  p : Bool
  x : Nat
  y : Nat

def firstWord (s : State) := copies X s.x++copies Y s.y
def secondWord (s : State) := copies A s.x++copies B s.y

def first (c : Control) (s : State) := atPhase c s.p (firstWord s)
def second (c : Control) (s : State) := atPhase c s.p (secondWord s)

def mid (c : Control) (s : State) : State :=
  ⟨rotate s.p s.y,scale c.x s.p*s.x,expand s.p s.y⟩
def finish (c : Control) (z : State) : State :=
  ⟨rotate z.p z.x,expand (!z.p) z.x,scale c.y (rotate z.p z.x)*z.y⟩
def turn (c : Control) (s : State) := finish c (mid c s)
def ticks (s : State) := 8*s.x+4*s.y
def cost (c : Control) (s : State) := ticks s+4*(mid c s).x+8*(mid c s).y

def state (c : Control) (s : State) : Nat → State
  | 0 => s
  | k+1 => state c (turn c s) k

def clock (c : Control) (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => cost c s+clock c (turn c s) k

def Stops (c : Control) (s : State) :=
  Halts CTS.next CTS.halted (first c s)

theorem lengths (s : State) :
    (firstWord s).length=ticks s ∧ (secondWord s).length=4*s.x+8*s.y := by
  simp only [firstWord,secondWord,List.length_append,copies.length]
  exact ⟨rfl,rfl⟩

theorem firstEmpty (s : State) : firstWord s=[] ↔ s.x=0 ∧ s.y=0 := by
  rw [←List.length_eq_zero_iff,(lengths s).1,ticks]
  omega

theorem firstPass (c : Control) (s : State) :
    pass (first c s)=second c (mid c s) := by
  change (⟨Code.shift (p:=program c) (slot s.p) (firstWord s).length,
    send c s.p (firstWord s)⟩ : CTS.Config (program c))=_
  rw [(lengths s).1,ticks,←Code.add,same,move]
  rw [firstWord,send,Eight.emit.append,copies.length,show X.length=8 from rfl,
    same,←send,←send,onX,onY]
  rfl

theorem secondPass (c : Control) (s : State) :
    pass (second c s)=first c (finish c s) := by
  change (⟨Code.shift (p:=program c) (slot s.p) (secondWord s).length,
    send c s.p (secondWord s)⟩ : CTS.Config (program c))=_
  rw [(lengths s).2,←Code.add,move,same]
  rw [secondWord,send,Eight.emit.append,copies.length,show A.length=4 from rfl,
    move,←send,←send,onA,onB]
  rfl

theorem middle (c : Control) (s : State) :
    iterateSource CTS.next (first c s) (ticks s)=second c (mid c s) := by
  rw [←(lengths s).1]
  exact (cycle _).trans (firstPass _ _)

theorem step (c : Control) (s : State) :
    iterateSource CTS.next (first c s) (cost c s)=first c (turn c s) := by
  rw [cost,Nat.add_assoc,plus,middle,←(lengths _).2,turn]
  exact (cycle _).trans (secondPass _ _)

theorem reached (c : Control) (s : State) (k : Nat) :
    iterateSource CTS.next (first c s) (clock c s k)=first c (state c s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [clock,plus,step,state,ih]

theorem advance (c : Control) (s : State) (k j : Nat) :
    state c s (k+j)=state c (state c s k) j := by
  induction k generalizing s with
  | zero => simp [state]
  | succ k ih => rw [Nat.succ_add,state,state,ih]

theorem successor (c : Control) (s : State) (k : Nat) :
    state c s (k+1)=turn c (state c s k) := advance c s k 1

theorem total (c : Control) (s : State) (k : Nat) :
    clock c s (k+1)=clock c s k+cost c (state c s k) := by
  induction k generalizing s with
  | zero => simp [clock,state]
  | succ k ih =>
    conv => lhs;rw [clock,ih]
    conv => rhs;rw [clock,state]
    rw [Nat.add_assoc]

theorem terminal (c : Control) (s : State) :
    Stops c s ↔ ∃k,(state c s k).x=0 ∧ (state c s k).y=0 := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro g
    have le (k : Nat) : k≤clock c s k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have u : ¬((state c s k).x=0 ∧ (state c s k).y=0) := fun e => g ⟨k,e⟩
        rw [total,cost,ticks]
        omega
    have late (k : Nat) : (iterateSource CTS.next (first c s) (t+k)).tape=[] := by
      change (iterateSource CTS.next (first c s) t).tape=[] at h
      rw [plus]
      generalize iterateSource CTS.next (first c s) t=d at h ⊢
      induction k with
      | zero => exact h
      | succ k ih => rw [iterateSource,show CTS.next d=d by rw [CTS.next,h]];exact ih
    have a := late (clock c s t-t)
    rw [Nat.add_sub_of_le (le t),reached] at a
    exact g ⟨t,(firstEmpty _).mp a⟩
  rintro ⟨k,e⟩
  refine ⟨clock c s k,?_⟩
  rw [CTS.halted,reached]
  exact (firstEmpty _).mpr e

theorem later (c : Control) (s : State) :
    Stops c s ↔ Stops c (turn c s) := by
  rw [terminal,terminal]
  constructor
  · rintro ⟨k,e⟩
    cases k with
    | zero =>
      change s.x=0 ∧ s.y=0 at e
      refine ⟨0,?_⟩
      simp only [state,turn,finish,mid,e.1,e.2,Nat.mul_zero]
      cases s.p <;> exact ⟨rfl,rfl⟩
    | succ k => exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨k+1,e⟩

end Rule30.DoubleRelay.Bobbin.Cross
