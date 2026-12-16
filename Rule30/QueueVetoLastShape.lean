import Rule30.QueueVetoLastPath

/-! Phase-free recognition on every command. The normalized
age modulo eight equals one precisely when only the inert
final marker is left, including the initial command case. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192

def mark (v : Word) := (2*body v+5)%8=1
def Final {p : Program} (s : Config p) := ¬halted s ∧ halted (next s)

inductive Shape (p : Program) : Config (expand p) → Prop where
  | zero (i : Fin p.size) (w : Word) : Shape p (stage p i 0 (input w))
  | one (i : Fin p.size) (w : Word) : Shape p (stage p i 1 (code w))
  | two (i : Fin p.size) (b : Bool) (w : Word) : Shape p (stage p i 2 (b::false::input w))
  | three (i : Fin p.size) (w : Word) : Shape p (stage p i 3 (false::input w))

variable {p : Program} {w : Word} {s : Config (expand p)}

theorem Shape.step (h : Shape p s) : Shape p (next s) := by
  cases h with
  | zero i v =>
    rw [input,advance,silent,if_pos rfl,List.append_nil]
    exact .one _ _
  | one i v =>
    cases v with
    | nil => exact .one _ []
    | cons b v =>
      rw [code,advance]
      exact .two _ _ _
  | two i b v =>
    rw [advance,active]
    cases b
    · exact .three _ _
    simp only [input,if_pos rfl,List.cons_append,←join]
    exact .three _ _
  | three i v =>
    rw [advance]
    have e : stage p i (3+1) (input v)=stage p (rot (p:=p) i) 0 (input v) := by
      rw [stage,stage,show 3+1=4 from rfl,wrap]
    change Shape p (stage p i 4 (input v))
    rw [e]
    exact .zero _ _

theorem shaped (p : Program) (w : Word) (j : Nat) : Shape p (path p w j) := by
  induction j with
  | zero =>
    rw [path_zero]
    exact .zero _ _
  | succ j ih => rw [path_next];exact ih.step

private theorem leadingLow (v : Word) : ¬mark (false::v) := by
  rw [mark,body,Bool.toNat_false]
  omega

private theorem leadingHigh (v : Word) : ¬mark (true::false::v) := by
  rw [mark,body,body,Bool.toNat_true,Bool.toNat_false]
  omega

theorem marker (v : Word) : mark (input v) ↔ v=[] := by
  cases v with
  | nil => exact iff_of_true rfl rfl
  | cons b v => exact iff_of_false (leadingHigh _) (by simp)

theorem Shape.exact (h : Shape p s) :
    (mark s.tape ↔ s.tape=[true]) ∧ (s.tape=[true] ↔ Final s) := by
  cases h with
  | zero i v =>
    have z : next (stage p i 0 (input v))=stage p i 1 (code v) := Rule30.QueueVeto.Last.one p i v
    rw [Final,z]
    change (mark (input v) ↔ input v=[true]) ∧ (input v=[true] ↔ ¬input v=[] ∧ code v=[])
    rw [marker]
    simp [input,empty]
  | one i v =>
    cases v with
    | nil => exact ⟨iff_of_false (by change ¬mark [];unfold mark;decide) (by simp [stage,code]),
        iff_of_false (by simp [stage,code]) (fun q => q.1 rfl)⟩
    | cons b v =>
      rw [Final,code,advance]
      exact ⟨iff_of_false (leadingLow _) (by simp [stage]),iff_of_false
        (by simp [stage]) (by simp [halted,stage])⟩
  | two i b v =>
    rw [Final,advance]
    cases b
    · exact ⟨iff_of_false (leadingLow _) (by simp [stage]),iff_of_false
        (by simp [stage]) (by simp [halted,stage])⟩
    exact ⟨iff_of_false (leadingHigh _) (by simp [stage]),iff_of_false
      (by simp [stage]) (by simp [halted,stage])⟩
  | three i v =>
    rw [Final,advance]
    exact ⟨iff_of_false (leadingLow _) (by simp [stage]),iff_of_false
      (by simp [stage]) (by simp [halted,stage,input])⟩

end Rule30.QueueVeto.Last
