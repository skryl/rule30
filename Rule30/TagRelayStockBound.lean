import Rule30.HiddenTileHollyQueue

/-! A fitting three-slot cyclic tag orbit that ever empties does so
within three traversals of its rule table. This bound is independent
of the contents of the program and seed. -/
namespace Rule30.TagRelay.Stock
open HiddenTile.Holly (Value)
open HiddenTile.Holly.Home.Queue (tape input fits Fits)
open HiddenTile.Ivy.Fifo (Word line takeOne table tick cursor)

variable {p : CTS.Program} {w u : Word} {j k : Nat}

theorem cycle (p : CTS.Program) (k : Nat) : table p (k+p.size)=table p k := by
  have h : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  rw [table,table,h]

theorem stays (e : line p w j=[]) (l : j≤k) : line p w k=[] := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  induction n with
  | zero => exact e
  | succ n h => rw [←Nat.add_assoc,tick,h (by omega)];rfl

private theorem drop (g : fits w) : fits w.tail := by
  rw [←g]
  generalize input w=i
  unfold fits
  decide +revert +kernel

private theorem suffix (r : Word) (g : fits (r++u)) : fits u := by
  induction r with
  | nil => exact g
  | cons b r h =>
    apply h
    simp only [List.cons_append] at g
    have d := drop g
    rw [List.tail_cons] at d
    exact d

private theorem useCard (g : fits (takeOne u w)) :
    takeOne (tape (input u)) w=takeOne u w := by
  cases w with
  | nil => rfl
  | cons b r =>
    cases b
    · rfl
    have z := suffix r (u:=u) g
    rw [z]

private abbrev Trio := Word × Word × Word

/-- The order is chronological. An arbitrary permutation is allowed
at the start, then held fixed while the three rows advance together. -/
private def profile (a : Fin 6) (m : Fin 3) : Trio :=
  let (x,y,z) : Trio := [
    ([true],[false,true],[true,true]),
    ([false,true],[true],[true,false,true]),
    ([true,true],[true],[true,true,true])][m.val]!
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)][a.val]!

private def pass (v : Word) (s : Trio) : Trio :=
  (takeOne v s.1,takeOne v s.2.1,takeOne v s.2.2)

private def separate (s : Trio) :=
  s.1≠s.2.1 ∧ s.1≠s.2.2 ∧ s.2.1≠s.2.2 ∧ s.1≠[] ∧ s.2.1≠[] ∧ s.2.2≠[]

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem start (i l m : Value)
    (g : separate (pass [] (tape i,tape l,tape m))) :
    ∃a, pass [] (tape i,tape l,tape m)=profile a 0 := by
  unfold separate at g
  rw [Fin.exists_fin_succ]
  rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_two]
  decide +revert +kernel

private theorem advance (a : Fin 6) (m : Fin 3) (v : Value)
    (h : separate (pass (tape v) (profile a m)))
    (b : fits (pass (tape v) (profile a m)).1)
    (c : fits (pass (tape v) (profile a m)).2.1)
    (d : fits (pass (tape v) (profile a m)).2.2) :
    ∃r,pass (tape v) (profile a m)=profile a r := by
  unfold separate at h
  unfold fits at b c d
  rw [Fin.exists_fin_succ]
  simp only [Fin.exists_fin_two]
  decide +revert +kernel

private theorem last (a : Fin 6) (m : Fin 3) :
    pass [] (profile a m)≠((profile a 0).2.1,(profile a 0).2.2,[]) := by
  decide +revert +kernel

private def triple (p : CTS.Program) (w : Word) (j : Nat) : Trio :=
  (line p w j,line p w (j+p.size),line p w (j+p.size+p.size))

private theorem step (p : CTS.Program) (w : Word) (j : Nat) :
    triple p w (j+1)=pass (table p j) (triple p w j) := by
  rw [triple,show j+1+p.size=j+p.size+1 by omega,
    show j+p.size+1+p.size=j+p.size+p.size+1 by omega,tick,tick,tick,cycle,cycle,cycle]
  rfl

private theorem stepCard (g : Fits p w) (j : Nat) :
    triple p w (j+1)=pass (tape (input (table p j))) (triple p w j) := by
  have h (k : Nat) (eq : table p k=table p j) :
      takeOne (tape (input (table p j))) (line p w k)=takeOne (table p j) (line p w k) :=
    useCard (by rw [←eq,←tick];exact g _)
  rw [step,pass,pass,triple]
  dsimp only
  rw [h j rfl,h _ (cycle p j),h _ ((cycle p _).trans (cycle p j))]

private theorem earlier {t : Nat} (z : line p w t=[]) (h : ∀i,i<t → line p w i≠[])
    (q : j<k) (b : k<t) (r : ∀m,table p (j+m)=table p (k+m)) :
    line p w j≠line p w k := by
  intro e
  have same (m : Nat) : line p w (j+m)=line p w (k+m) := by
    induction m with
    | zero => exact e
    | succ m ih => rw [←Nat.add_assoc,←Nat.add_assoc,tick,tick,ih,r]
  apply h (j+(t-k)) (by omega)
  rw [same,show k+(t-k)=t by omega,z]

private theorem different {t : Nat} (z : line p w t=[]) (h : ∀i,i<t → line p w i≠[])
    (b : j+p.size+p.size<t) : separate (triple p w j) := by
  have l := p.positive
  have q (i m : Nat) : table p (i+m)=table p (i+p.size+m) := by
    rw [show i+p.size+m=i+m+p.size by omega,cycle]
  exact ⟨earlier z h (by omega) (by omega) (q j),
    earlier z h (by omega) b (fun m => (q j m).trans (q (j+p.size) m)),
    earlier z h (by omega) b (q (j+p.size)),h _ (by omega),h _ (by omega),h _ b⟩

private theorem short (g : Fits p w) (z : line p w k=[]) (h : ∀i,i<k → line p w i≠[]) :
    k≤3*p.size := by
  apply Decidable.byContradiction
  intro bad
  let a := k-3*p.size-1
  have r : k=a+p.size+p.size+p.size+1 := by unfold a;omega
  have pos := p.positive
  have zero : table p (a+p.size+p.size+p.size)=[] := by
    let t := a+p.size+p.size+p.size
    have e : takeOne (table p t) (line p w t)=[] := by rw [←tick,←r];exact z
    have l := h t (by unfold t;omega)
    have v := g t
    cases q : line p w t with
    | nil => exact False.elim (l q)
    | cons b d =>
      rw [q] at e v
      cases b
      · change d=[] at e
        subst d
        exact False.elim (by revert v;unfold fits;decide)
      simpa [takeOne] using (show table p t=[] from (List.append_eq_nil_iff.mp
        (show d++table p t=[] from e)).2)
  have y := zero
  rw [cycle,cycle,cycle] at y
  have d : separate (pass [] (tape (input (line p w a)),
      tape (input (line p w (a+p.size))),tape (input (line p w (a+p.size+p.size))))) := by
    rw [g _,g _,g _,←y]
    change separate (pass (table p a) (triple p w a))
    rw [←step]
    exact different z h (by omega)
  obtain ⟨perm,q⟩ := start _ _ _ d
  rw [g _,g _,g _,←y] at q
  change pass (table p a) (triple p w a)=_ at q
  rw [←step] at q
  have move (n : Nat) (l : n<p.size) : ∃m,triple p w (a+1+n)=profile perm m := by
    induction n with
    | zero => exact ⟨0,q⟩
    | succ n ih =>
      obtain ⟨m,b⟩ := ih (by omega)
      have u := stepCard g (a+1+n)
      rw [b] at u
      rw [←Nat.add_assoc,u]
      apply advance
      · rw [←u];exact different z h (by omega)
      · rw [←u];exact g _
      · rw [←u];exact g _
      rw [←u];exact g _
  obtain ⟨m,b⟩ := move (p.size-1) (by omega)
  rw [show a+1+(p.size-1)=a+p.size by omega] at b
  apply last perm m
  rw [←b,←q,←y]
  have e := step p w (a+p.size)
  rw [cycle] at e
  rw [←e,triple,triple]
  dsimp only
  rw [show a+p.size+1=a+1+p.size by omega,show a+1+p.size+p.size+p.size=k by omega,z,y]

theorem bound (g : Fits p w) (h : Halts CTS.next CTS.halted (CTS.initial p w)) :
    line p w (3*p.size)=[] := by
  obtain ⟨k,z⟩ := h
  change line p w k=[] at z
  induction k with
  | zero => exact stays z (Nat.zero_le _)
  | succ k ih =>
    by_cases a : line p w k=[]
    · exact ih a
    exact stays z (short g z (fun i l e => a (stays e (by omega))))

theorem answer (g : Fits p w) (l : 3*p.size≤k) :
    line p w k=[] ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  ⟨fun z => ⟨k,z⟩,fun h => stays (bound g h) l⟩

end Rule30.TagRelay.Stock
