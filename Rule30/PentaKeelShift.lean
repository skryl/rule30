import Rule30.PentaKeelContinue

/-! A continuation runs the cyclic table at its original phase. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word line cursor table)
set_option Elab.async false

variable (p : CTS.Program)

def shift (k : Nat) : CTS.Program where
  size := p.size
  positive := p.positive
  rules i := table p (k+i.val)

theorem tailRule (k i : Nat) (b : Bool) :
    Veil.issue (shift p k) i b=Veil.issue p (k+i) b := by
  cases b with
  | false => rfl
  | true =>
    change table p (k+i%p.size)=table p (k+i)
    unfold table
    congr 1
    exact Fin.ext (Nat.add_mod_mod k i p.size)

variable {w : Word} {u : Nat} {R : Nat → Bool}
local notation "F" => follow p R u

theorem appendOn (h : Signal w u R) {i k : Nat} {d : Bool} {v : Word}
    (a : Valid (F i) (issued w k (d::v))) (j : Nat) (l : j≤(Veil.issue p k d).length) :
    let out := Veil.issue p k d
    Valid (F (i+1+j)) (issued w (k+1) (v++out.take j) (out.length-j)) := by
  let out := Veil.issue p k d
  change Valid (F (i+1+j)) (issued w (k+1) (v++out.take j) (out.length-j))
  change j≤out.length at l
  induction j with
  | zero => rw [List.take_zero,List.append_nil];exact popOn p h a
  | succ j ih =>
    have y := ih (by omega)
    have b : out.length-j=out.length-(j+1)+1 := by omega
    rw [b] at y
    have m := writeOn p h y
    rw [←b,output p k d j l,List.append_assoc] at m
    rw [List.take_succ_eq_append_getElem (show j<out.length by omega)]
    exact m

theorem continueOn (h : Signal w u R) {i k : Nat} {d : Bool} {v : Word}
    (a : Valid (F i) (issued w k (d::v))) :
    let out := Veil.issue p k d
    Valid (F (i+1+out.length)) (issued w (k+1) (v++out)) := by
  have z := appendOn p h a _ (Nat.le_refl _)
  dsimp only at z
  rw [Nat.sub_self,List.take_length] at z
  exact z

def span (k : Nat) (z : Word) (i : Nat) := 2*i+(line (shift p k) z i).length-z.length

variable {k : Nat} {z : Word}

theorem project (h : Signal w u R) (a : Valid u (issued w k z)) (i : Nat)
    (l : ∀j<i,line (shift p k) z j≠[]) :
    Valid (F (span p k z i)) (issued w (k+i) (line (shift p k) z i)) := by
  induction i with
  | zero =>
    rw [span,show line (shift p k) z 0=z by rfl,Nat.mul_zero,Nat.zero_add,Nat.sub_self,
      follow,Nat.add_zero]
    exact a
  | succ i ih =>
    have b := l i (by omega)
    have g := growth (shift p k) z i b
    have c := ih (fun j e => l j (by omega))
    obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil b
    rw [e,List.length_cons] at g
    rw [e] at c
    have m := Veil.update (shift p k) z i d v e
    rw [tailRule] at m
    have f : span p k z (i+1)=span p k z i+1+(Veil.issue p (k+i) d).length := by
      rw [span,span,m,e,List.length_append,List.length_cons];omega
    rw [f,m,←Nat.add_assoc]
    exact continueOn p h c

theorem correct (h : Signal w u R) (a : Valid u (issued w k z)) :
    reports p R u ↔ ∃i,line (shift p k) z i=[] := by
  constructor
  · rintro ⟨i,b⟩
    by_cases g : ∃j,line (shift p k) z j=[]
    · exact g
    have l : ∀j,line (shift p k) z j≠[] := fun j h => g ⟨j,h⟩
    have m := (project p h a (i+z.length) (fun j _ => l j)).2.1
    obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil (l (i+z.length))
    rw [e] at m
    have q := quietOn p (show i≤span p k z (i+z.length) by rw [span];omega)
      (m.trans (by simp [done,issued,service,cipher]))
    rw [q] at b
    contradiction
  rintro ⟨i,g⟩
  induction i with
  | zero =>
    have e := (project p h a 0 (by omega)).2.1
    rw [g] at e
    exact ⟨_,e.trans (by simp [done,issued,service,cipher])⟩
  | succ i ih =>
    by_cases b : line (shift p k) z i=[]
    · exact ih b
    have l : ∀j<i+1,line (shift p k) z j≠[] := by
      intro j f
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ f) with rfl|e
      · exact b
      exact Veil.earlier_live _ _ _ b j e
    have m := (project p h a (i+1) l).2.1
    rw [g] at m
    exact ⟨_,m.trans (by simp [done,issued,service,cipher])⟩

end Rule30.Penta.Keel
