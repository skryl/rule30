import Rule30.PentaSailStep

/-! The physical search and its comparison go forward in ordinary
time. Its address formula requires only the current date and the
program. Different searches may jump east faster than light. -/
namespace Rule30.Penta.Sail
open HiddenTile.Ivy.Fifo (Word line)
open Veil.Boot (board)
set_option Elab.async false

variable (p : CTS.Program) {s : Nat}
local notation "X" => panel.stream s

theorem realize (n : Nat) (g : Reed.Grows p panel X n) :
    ∃ N, n≤N ∧ Grows p X N ∧
      walk p X N=stamp (Reed.walk p panel X n) := by
  induction n with
  | zero =>
    refine ⟨0,Nat.le_refl _,fun _ h => False.elim (by omega),?_⟩
    rw [walk,Reed.walk,stamp,floor,Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    obtain ⟨N,l,h,a⟩ := ih (fun _ b => g _ (by omega))
    have e := g n (by omega)
    rw [Reed.walk] at e ⊢
    have r : Reed.empty (Reed.walk p panel X n)=false := by
      apply Bool.eq_false_iff.mpr
      intro u
      exact Nat.ne_of_lt e (Reed.stable _ _ _ u).symm
    obtain ⟨v,m⟩ := run p r a h e
    exact ⟨N+2*depth p (Reed.walk p panel X n)+2,by omega,m,v⟩

theorem stopped (x : Row) {i : Nat} (h : alarm (walk p x i)=true) :
    walk p x (i+1)=walk p x i := by rw [walk];simp [step,h]

theorem first (w : Word) (w0 : w≠[]) (k : Nat) (h : line p w k=[])
    (l : ∀ j<k,line p w j≠[]) :
    let x := board panel w
    ∃ i, 2*k≤i ∧ Grows p x i ∧ alarm (walk p x i)=true := by
  obtain ⟨f,v⟩ := Reed.first_report p panel w w0 k h l
  have z : Reed.Grows p panel (board panel w) (2*k) := fun i a => (f i a).1
  obtain ⟨i,a,g,y⟩ := realize p (2*k) z
  refine ⟨i,a,g,?_⟩
  unfold board
  rw [alarm,y,recover_first p]
  exact v _ (Nat.le_refl _)

theorem always (w : Word) (live : ∀ k,line p w k≠[]) (i : Nat) :
    walk p (board panel w) i<walk p (board panel w) (i+1) := by
  have g : Reed.Grows p panel (board panel w) (i+1) :=
    fun j _ => Reed.grows p panel w live j
  obtain ⟨N,h,b,_⟩ := realize p (i+1) g
  exact b i h

theorem source (w : Word) (w0 : w≠[]) :
    detects p (board panel w) ↔ ∃k,line p w k=[] := by
  constructor
  · rintro ⟨i,h⟩
    by_cases f : ∃k,line p w k=[]
    · exact f
    exfalso
    have a := always p w (fun j u => f ⟨j,u⟩) i
    exact Nat.ne_of_lt a (stopped p _ h).symm
  rintro ⟨k,h⟩
  induction k with
  | zero => exact False.elim (w0 h)
  | succ k ih =>
    by_cases u : line p w k=[]
    · exact ih u
    have a : ∀ j<k+1,line p w j≠[] := by
      intro j f
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ f) with rfl|b
      · exact u
      exact Veil.earlier_live p w k u j b
    obtain ⟨n,_,_,z⟩ := first p w w0 (k+1) h a
    exact ⟨n,z⟩

theorem fixed (a : Two.CM.Table) (c : Two.CM.State) :
    detects Fixed.source ((Veil.Boot.code [false]).row (CM.input a c)) ↔
      Two.CM.Terminates a c := by
  rw [Veil.Boot.raw]
  exact (source Fixed.source _ (Reed.valid a c)).trans (CM.terminates a c)

end Rule30.Penta.Sail
