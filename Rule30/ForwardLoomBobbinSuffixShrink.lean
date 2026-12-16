import Rule30.ForwardLoomBobbinSuffix

/-! Either some rotation shortens a word, or a leading lineage can grow until the average forces a shorter alternative. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Suffix

open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {n m : Nat} {w u v : Tape}

/-- Paths are written last rotation first, so pushing an extra step is cons. -/
def walk (w : Tape) : Tape → Tape
  | [] => w
  | p::ps => step p (walk w ps)

theorem walk.append (w a b : Tape) :
    walk w (a++b)=walk (walk w b) a := by
  induction a with
  | nil => rfl
  | cons r a ih => rw [List.cons_append,walk,ih,walk]

theorem held (w : Tape) (n : Nat) (b : ∀p, n≤(step p w).length)
    (l : w.length=n) (p : Digit) : (step p w).length=n := by
  have a := average w
  have d := b 0
  have e := b 1
  have f := b 2
  have g := b 3
  have h := b 4
  have z : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  rcases z p with rfl|rfl|rfl|rfl|rfl <;> omega

def head (n : Nat) (r : Digit) (w : Tape) := List.replicate n (2 : Digit)++r::w

theorem leading (n : Nat) (r : Digit) (w : Tape) :
    step 4 (List.replicate n (2 : Digit)++r::w)=
      List.replicate n (2 : Digit)++step 4 (r::w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have f (u : Tape) : step 4 (2::u)=2::step 4 u := by
      rw [step,rotate,List.map_cons,offsets,send.cons]
      rfl
    rw [List.replicate_succ,List.cons_append,f,ih,List.cons_append]

theorem grow (n : Nat) (w : Tape) :
    step 4 (step 4 (step 4 (head n 3 w)))=
    head (n+1) 3 (step 4 (step 4 (step 4 w))) := by
  have a (u : Tape) : step 4 (3::u)=1::step 4 u := by
    rw [step,rotate,List.map_cons,offsets,send.cons];rfl
  have b (u : Tape) : step 4 (1::u)=0::step 4 u := by
    rw [step,rotate,List.map_cons,offsets,send.cons];rfl
  have c (u : Tape) : step 4 (0::u)=2::3::step 4 u := by
    rw [step,rotate,List.map_cons,offsets,send.cons];rfl
  rw [head,leading,a,leading,b,leading,c,head,List.replicate_succ',List.append_assoc]
  rfl

theorem expand (a : w≠[]) (m : Nat) :
    ∃ps v,ps.length=3*m+1 ∧ walk w ps=head (m+1) 3 v := by
  induction m with
  | zero =>
    cases w with
    | nil => contradiction
    | cons r w =>
      have f : ∀r : Digit,4-r+r=4 := by decide
      refine ⟨[4-r],step (4-r) w,rfl,?_⟩
      rw [walk,walk,step,rotate,List.map_cons,f,offsets,send.cons]
      rfl
  | succ m ih =>
    obtain ⟨ps,v,l,e⟩ := ih
    refine ⟨4::4::4::ps,step 4 (step 4 (step 4 v)),by simp only [List.length_cons];omega,?_⟩
    rw [walk,walk,walk,e,grow]

theorem shrink (a : w≠[]) :
    ∃ps,ps.length≤3*w.length+1 ∧ (walk w ps).length<w.length := by
  apply Classical.byContradiction
  intro h
  have fixed (ps : Tape) (l : ps.length≤3*w.length+1) : (walk w ps).length=w.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.length_cons] at l
      apply held _ _ _ (ih (by omega))
      exact fun r => Nat.le_of_not_lt (fun u => h ⟨r::ps,l,u⟩)
  obtain ⟨ps,v,l,e⟩ := expand a w.length
  have size := fixed ps (by omega)
  rw [e,head,List.length_append,List.length_replicate,List.length_cons] at size
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Suffix
