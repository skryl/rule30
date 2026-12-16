import Rule30.PentaReedRun
import Rule30.PentaCM

/-! One raw Rule 30 cell per date on a single orbit. The external
reader starts at zero and recognizes ordinary queue exhaustion with
a fixed predicate of its current date. No reporting calendar. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass
open Veil.Boot (board code)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

private theorem nonempty_input {n : Nat} (p : Fin n → Two.Instr (Fin n))
    (s : Two.Config (Fin n)) : Five.input p s≠[] := by
  have h : Five.digits p s≠[] :=
    Penta.nonempty (Counter.alphabet n) (Counter.controller p) (Counter.input_ne s)
  obtain ⟨d,u,g⟩ := List.exists_cons_of_ne_nil h
  rw [Five.input,g,Binary.input,Binary.encode,List.flatMap_cons]
  simp [Binary.block]

theorem valid (p : Two.CM.Table) (s : Two.CM.State) : CM.input p s≠[] :=
  nonempty_input _ _

theorem grows (p : CTS.Program) (q : Queue.Panel) (w : Word)
    (h : ∀k,line p w k≠[]) (i : Nat) :
    walk p q (board q w) i<walk p q (board q w) (i+1) := by
  have a := (run_at p q w (h 0) (i+1) (fun j _ => h j)).2
  exact a i (by rw [count];omega)

theorem first_report (p : CTS.Program) (q : Queue.Panel) (w : Word) (w0 : w≠[])
    (k : Nat) (h : line p w k=[]) (l : ∀j<k,line p w j≠[]) :
    let x := board q w
    (∀ i<2*k, walk p q x i < walk p q x (i+1) ∧ empty (walk p q x i)=false) ∧
    (∀ i,2*k≤i → empty (walk p q x i)=true) := by
  have a := (run_at p q w w0 k l).2
  have v := (answer p q w w0 k l).mpr h
  rw [count,h,List.length_nil,Nat.add_zero] at a v
  constructor
  · intro i b
    refine ⟨a i b,Bool.eq_false_iff.mpr fun e => ?_⟩
    have f := hold p q (board q w) i (i+1) (by omega) e
    exact Nat.ne_of_lt (a i b) f.symm
  intro i b
  rw [hold p q _ _ _ b v]
  exact v

theorem universal (d : Word) (p : Two.CM.Table) (s : Two.CM.State) :
    detects Fixed.source (Chime.device d) ((code d).row (CM.input p s)) ↔
    Two.CM.Terminates p s := by
  rw [Veil.Boot.raw,result _ _ _ (valid p s)]
  exact CM.terminates p s

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    detects Fixed.source (Chime.device [false]) ((code [false]).row (CM.input p s)) ↔
    Two.CM.Terminates p s := universal _ p s

end Rule30.Penta.Reed
