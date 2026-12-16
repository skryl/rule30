import Rule30.PentaVeilStep

/-! A single compiled orbit supplies every head and every mask.
No additional reader state is passed from one opening to the next. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy
open Fifo (line)
set_option Elab.async false

def Compatible (m k : Nat) (M : Key) (w : List Bool) : Prop :=
  m≤k+w.length ∧ ∀ i, k+i<m → w[i]?=some (M (k+i))

theorem Compatible.head {m k : Nat} {M : Key} {w : List Bool} {d : Bool}
    (h : Compatible m k M (d::w)) (l : k<m) : M k=d :=
  (Option.some.inj (h.2 0 l)).symm

theorem Compatible.next {m k : Nat} {M : Key} {w : List Bool} {d : Bool}
    (h : Compatible m k M (d::w)) (v : List Bool) : Compatible m (k+1) M (w++v) := by
  have l := h.1
  rw [List.length_cons] at l
  refine ⟨by rw [List.length_append];omega,?_⟩
  intro i u
  have g := h.2 (i+1) (by omega)
  rw [List.getElem?_cons_succ,show k+(i+1)=k+1+i by omega] at g
  rw [List.getElem?_append_left (by omega),g]

theorem update (p : CTS.Program) (w : List Bool) (k : Nat) (d : Bool) (v : List Bool)
    (e : line p w k=d::v) : line p w (k+1)=v++issue p k d := by
  rw [Fifo.tick,e,Fifo.takeOne,issue]
  cases d <;> simp

variable (p : CTS.Program) (q : Panel) (w : List Bool)

theorem earlier_live (k : Nat) (h : line p w k≠[]) : ∀ i<k,line p w i≠[] := by
  induction k with
  | zero => omega
  | succ k ih =>
    have l : line p w k≠[] := by
      intro e
      apply h
      rw [Fifo.tick,e,Fifo.takeOne]
    intro i b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|g
    · exact l
    · exact ih l i g

def Loaded (q : Panel) (w : List Bool) (s : Nat) :=
  ∀ i, ∀ l : i<w.length, mask q w.length s i=w[i]

section
variable {s : Nat} (known : Loaded q w s)
include known

theorem certified (k : Nat) (u : ∀ i<k,line p w i≠[]) :
    let M := mask q w.length s
    Compatible w.length k M (line p w k) ∧
      opening p q (q.stream s) w.length k = face w.length k M (line p w k) := by
  induction k with
  | zero =>
    change Compatible w.length 0 _ w ∧ start w.length=face w.length 0 _ w
    refine ⟨⟨by omega,?_⟩,(begin_at _ _).symm⟩
    intro i l
    rw [Nat.zero_add] at l ⊢
    rw [List.getElem?_eq_getElem l,known i l]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun i h => u i (by omega))
    cases e : line p w k with
    | nil => exact False.elim (u k (by omega) e)
    | cons d v =>
      rw [e] at a b
      rw [update p w k d v e]
      refine ⟨a.next _,?_⟩
      change advance p q (q.stream s) (opening p q (q.stream s) w.length k)=_
      rw [b]
      exact advance_eq _ _ _ _ _ _ _ a.1 a.head

theorem read_phase (k : Nat) (h : line p w k≠[]) :
    head q (q.stream s) (opening p q (q.stream s) w.length k)=(line p w k).head?.getD false := by
  obtain ⟨a,b⟩ := certified p q w known k (earlier_live p w k h)
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [e] at a b
  rw [b,e]
  exact physical _ _ _ _ _ _ a.1 a.head

theorem layout (k : Nat) (u : ∀ i<k,line p w i≠[]) :
    let t := opening p q (q.stream s) w.length k
    cursor t=k ∧ width t=k+(line p w k).length ∧ origin t=w.length ∧ t<8^(width t) := by
  obtain ⟨a,b⟩ := certified p q w known k u
  obtain ⟨f,g,j⟩ := parse _ _ (mask q w.length s) _ a.1
  dsimp only;rw [b,g]
  exact ⟨f,rfl,j,small ..⟩

end

theorem loads : Loaded q w (install q w) := calibrated q w

theorem follows (k : Nat) (u : ∀ i<k,line p w i≠[]) :
    let M := mask q w.length (install q w)
    Compatible w.length k M (line p w k) ∧
      whenAt p q w k = face w.length k M (line p w k) :=
  certified p q w (loads q w) k u

theorem reads (k : Nat) (h : line p w k≠[]) :
    head q (board q w) (whenAt p q w k)=(line p w k).head?.getD false :=
  read_phase p q w (loads q w) k h

theorem dimensions (k : Nat) (u : ∀ i<k,line p w i≠[]) :
    let t := whenAt p q w k
    cursor t=k ∧ width t=k+(line p w k).length ∧ origin t=w.length ∧ t<8^(width t) :=
  layout p q w (loads q w) k u

end Rule30.Penta.Veil
