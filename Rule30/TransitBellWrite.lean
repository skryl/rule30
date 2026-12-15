import Rule30.TransitBellHead

/-!
Identical input, different programs. The positive event consumes
a freshly generated one. Deleting that appendant removes the event
while preserving all observed sets after enough initial zeros.
-/
namespace Rule30.Transit.Stride.Chime
open Rotor.Front.Pair.Compass
open Plan (Target)
open Pulse (Word)
open CTS (Config next)
open Queue.Filter (Mark)
open ForwardSlice (Walk)

def erase : Target where
  prog := ⟨4,by decide,fun _ => []⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro;exact Nat.zero_le _

theorem rotation (p : Target) (w : Word) (n : Nat) (q : Fin p.prog.size) :
    Halts next p.marked (⟨q,List.replicate n false++w⟩ : Config p.prog) ↔
      Halts next p.marked ⟨⟨(q.val+n)%p.prog.size,Nat.mod_lt _ p.prog.positive⟩,w⟩ := by
  induction n generalizing q with
  | zero => simp [Nat.mod_eq_of_lt q.isLt]
  | succ n ih =>
    have a : ((p.inc q).val+n)%p.prog.size=(q.val+(n+1))%p.prog.size := by
      rw [Target.inc]
      dsimp only
      rw [Nat.mod_add_mod,show q.val+1+n=q.val+(n+1) by omega]
    have b : (⟨((p.inc q).val+n)%p.prog.size,Nat.mod_lt _ p.prog.positive⟩ : Fin p.prog.size)=
        ⟨(q.val+(n+1))%p.prog.size,Nat.mod_lt _ p.prog.positive⟩ := Fin.ext a
    rw [←b,←ih,List.replicate_succ,List.cons_append]
    constructor
    · rintro ⟨t,g⟩
      cases t with
      | zero => exact absurd g.2 (by change ¬some false=some true;decide)
      | succ t => exact ⟨t,g⟩
    rintro ⟨t,g⟩
    exact ⟨t+1,g⟩

theorem pad (p : Target) (w : Word) (n : Nat) :
    Mark p (List.replicate (n*p.prog.size) false++w) ↔ Mark p w := by
  have a := rotation p w (n*p.prog.size) ⟨0,p.prog.positive⟩
  have b : (⟨(0+n*p.prog.size)%p.prog.size,Nat.mod_lt _ p.prog.positive⟩ : Fin p.prog.size)=
      ⟨0,p.prog.positive⟩ := Fin.ext (by simp)
  rw [b] at a
  exact a

def tape (n : Nat) := List.replicate (n*4) false++[true]

theorem written (n : Nat) : Mark Bell.four (tape n) ∧ ¬Mark erase (tape n) := by
  refine ⟨(pad _ [true] n).mpr ⟨1,rfl,rfl⟩,?_⟩
  intro e
  obtain ⟨t,f⟩ := (pad erase [true] n).mp e
  cases t with
  | zero => exact absurd (congrArg Fin.val f.1) (by change ¬(0:Nat)=1;decide)
  | succ t =>
    exact Queue.silent (p:=erase) (c:=next (CTS.initial erase.prog [true])) rfl t f

theorem sameTape {d : Walk} {m : Nat} (h : Stays d) (a : Int) (clock : 0<m) (z : Nat) :
    ∃ N : Nat, ∀ n≥N, Mark Bell.four (tape n) ∧ ¬Mark erase (tape n) ∧
      views d a m z (Bell.input Bell.four (tape n))=
      views d a m z (Bell.input erase (tape n)) := by
  obtain ⟨N,g⟩ := hidden h a clock z
  refine ⟨N+1,?_⟩
  intro n l
  refine ⟨(written n).1,(written n).2,?_⟩
  have b : tape n=zeros (n*4-1)++[true] := by
    rw [tape,zeros,show n*4-1+1=n*4 by omega]
  rw [b]
  exact g _ (by omega) _ _ (matching (p:=Bell.four) (q:=erase) rfl rfl) _ _ _ _

end Rule30.Transit.Stride.Chime
