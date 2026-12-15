import Rule30.CompassBellCrestTempoFieldCarryClave

/-! After writing the generated queue grows by one full command at each rotation. Every step has an occupied head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def queue (w : Word) : Nat → Word
  | 0 => false::w
  | j+1 => (queue w j).tail++[false,false]

theorem written (w v : Word) :
    let x := cfg 0 (w.flatMap writer++v)
    go x (8*w.length)=cfg 0 (v++w.flatMap command) ∧
      ∀i,i<8*w.length → ¬marked (go x i) := by
  induction w generalizing v with
  | nil =>
    simp [go,iterateSource]
  | cons b w ih =>
    obtain ⟨a,c⟩ := ih (v++command b)
    dsimp only at a c ⊢
    rw [List.flatMap_cons,List.flatMap_cons,List.length_cons,List.append_assoc,
      show 8*(w.length+1)=8+8*w.length by omega,plus,write,List.append_assoc,a,List.append_assoc]
    refine ⟨rfl,?_⟩
    intro i l
    by_cases q : i<8
    · exact safe b _ _ q
    rw [show i=8+(i-8) by omega,plus,write,List.append_assoc]
    exact c _ (by omega)

theorem opened (w : Word) :
    go (begin w) (makes w)=cfg 0 ((queue w 0).flatMap command) ∧
      ∀i,i<makes w → ¬marked (go (begin w) i) := by
  have h := written (false::w) []
  simp only [List.append_nil,List.nil_append] at h
  exact h

theorem size (w : Word) (j : Nat) : (queue w j).length=w.length+1+j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [queue,List.length_append,List.length_tail,ih]
    simp;omega

theorem get (w : Word) (j i : Nat) : ((queue w j)[i]?).getD false=symbol w (j+i) := by
  induction j generalizing i with
  | zero => simp [queue,symbol]
  | succ j ih =>
    rw [queue,show j+1+i=j+(i+1) by omega,←ih,←List.getElem?_tail]
    generalize (queue w j).tail=u
    by_cases l : i<u.length
    · rw [List.getElem?_append_left l]
    rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : u.length≤i)]
    cases i-u.length with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem present (w : Word) (j : Nat) : queue w j=symbol w j::(queue w j).tail := by
  have q := get w j 0
  have l := size w j
  cases a : queue w j with
  | nil => rw [a,List.length_nil] at l;omega
  | cons b u =>
    rw [a] at q
    exact congrArg (fun b => b::u) q

theorem enters (w : Word) (j : Nat) :
    go (begin w) (turn w j)=cfg 0 ((queue w j).flatMap command) := by
  induction j with
  | zero => exact (opened w).1
  | succ j ih =>
    rw [show turn w (j+1)=turn w j+8 by unfold turn;omega,plus,ih,queue]
    have p := congrArg (List.flatMap command) (present w j)
    rw [p,List.flatMap_cons,append,List.flatMap_append];rfl

theorem leads (w : Word) (j : Nat) :
    go (begin w) (turn w j)=cfg 0 (command (symbol w j)++(queue w j).tail.flatMap command) := by
  rw [enters,congrArg (List.flatMap command) (present w j),List.flatMap_cons]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
