import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityTape

/-! One local event and no externally chosen deadline.
A low at ray 9 first occurs at tick 4k+5 precisely when
the first occupied slot has index k. Its two neighbours
simultaneously give the new and complemented old bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)

def Fires (x : Row) (u : Nat) :=
  ray x u 9=false ∧ ∀t : Nat,t<u → ray x t 9=true

variable {w : Tape} {k u : Nat} {b : Bool} (v : Bool) (y : Row)

theorem first (e : First w k b) :
    let x := prepare v w y
    Fires x (4*k+5) ∧ ray x (4*k+5) 8=b ∧ ray x (4*k+5) 10=(!v) ∧
      ray x (4*k+6) 10=(v == b) := by
  have z := launch e v y
  obtain ⟨p,a,d⟩ := write z
  exact ⟨⟨a,fun _ l => waiting z (by unfold arrival;omega)⟩,p,d,compare z⟩

theorem find (h : w k=some b) : ∃i : Nat,∃c : Bool,First w i c := by
  suffices v : ∀n : Nat,∀j : Nat,j≤n → ∀a : Bool,w j=some a → ∃i c,First w i c from
    v k k (Nat.le_refl _) b h
  intro n
  induction n with
  | zero =>
    intro j l a g
    exact ⟨j,a,g,fun _ e => False.elim (by omega)⟩
  | succ n ih =>
    intro j l a g
    by_cases f : ∀i : Nat,i<j → w i=none
    · exact ⟨j,a,g,f⟩
    apply Classical.byContradiction
    intro q
    apply f
    intro i r
    cases z : w i with
    | none => rfl
    | some d => exact False.elim (q (ih i (by omega) d z))

theorem noRecord (e : ∀i : Nat,w i=none) (u : Nat) :
    ray (prepare v w y) u 9=true := by
  rw [empty _ e,high]

theorem any : (∃t : Nat,ray (prepare v w y) t 9=false) ↔ ∃i : Nat,∃c : Bool,w i=some c := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro bad
    have e (i : Nat) : w i=none := by
      cases f : w i with
      | none => rfl
      | some c => exact False.elim (bad ⟨i,c,f⟩)
    rw [noRecord v y e] at h
    contradiction
  rintro ⟨i,c,h⟩
  obtain ⟨j,d,f⟩ := find h
  exact ⟨_,(first v y f).1.1⟩

theorem unique {x : Row} {t : Nat} (e : Fires x u) (g : Fires x t) : u=t := by
  rcases Nat.lt_trichotomy u t with l|l|l
  · have f := e.1
    rw [g.2 u l] at f
    contradiction
  · exact l
  have f := g.1
  rw [e.2 t l] at f
  contradiction

theorem exactTime : Fires (prepare v w y) u ↔ ∃i c,First w i c ∧ u=4*i+5 := by
  constructor
  · intro h
    obtain ⟨i,c,e⟩ := (any v y).mp ⟨u,h.1⟩
    obtain ⟨m,d,g⟩ := find e
    exact ⟨m,d,g,unique h (first v y g).1⟩
  rintro ⟨i,c,e,rfl⟩
  exact (first v y e).1

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
