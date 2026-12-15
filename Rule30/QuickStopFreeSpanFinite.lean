import Rule30.QuickStopFreeSpanDistance

/-! Finite witnesses for remote influence on a single deadline, with arbitrary later data. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

theorem distance : At 2501 := by
  have h : 66<Chord.total true := by decide
  have g := Chord.baseline true
  have s : Chord.site true 66=2522 := by decide +kernel
  refine ⟨_,master,↑(Chord.site true 66),g.1,last.1,by rw [s];decide,?_,?_,Chord.always g,last.ring⟩
  · intro j l
    rw [master,Chord.flip,if_neg l]
  exact Ne.symm ((Chord.single h _ _).mpr rfl)

def Decision (x : Row) (k : Nat) (answer : Prop) :=
  ∀z,Prefix x z (radius k) → (reports z (due k) ↔ answer)

/-- The two finite inputs differ in exactly one physical cell.
Both decisions at this date are independent of the remaining east. -/
def Witness (n k : Nat) :=
  ∃(u v : List Bool) (i : Int),u.length=radius k ∧ v.length=radius k ∧
    21+↑n≤i ∧ i<21+↑(radius k) ∧
    (∀j,j≠i → code.row u j=code.row v j) ∧ code.row u i≠code.row v i ∧
    Decision (code.row u) k False ∧ Decision (code.row v) k True

theorem robust (a : Primed x) (k : Nat) : Decision x k (reports x (due k)) :=
  fun _ q => ⟨q.symm.ringAt (q.prime a) a (Nat.le_refl _),q.ringAt a (q.prime a) (Nat.le_refl _)⟩


theorem fixed (a : Primed x) (k : Nat) :
    Decision (code.row (take x (radius k))) k (reports x (due k)) :=
  fun _ p => robust a k _ ((copy a _).trans p)

theorem suffix (x y : Row) (u : Int) (l : 21+↑n≤u) :
    code.row (take x n) u=code.row (take y n) u := by
  obtain ⟨j,rfl⟩ : ∃j : Nat,u=21+↑j := ⟨(u-21).toNat,by omega⟩
  rw [literal,literal,List.getElem?_eq_none (by rw [length];omega),
    List.getElem?_eq_none (by rw [length];omega)]

theorem witness (a : Primed x) (b : Primed y) (q : ¬reports x (due k))
    (g : reports y (due k)) (l : n≤i) (u : i<radius k)
    (d : ∀j : Int,j≠21+↑i → x j=y j) : Witness n k := by
  have p := copy a (radius k)
  have r := copy b (radius k)
  refine ⟨_,_,21+↑i,length x _,length y _,by omega,by omega,?_,?_,?_,?_⟩

  · intro j t
    by_cases h : j<21+↑(radius k)
    · rw [←p j h,←r j h,d j t]
    exact suffix x y j (by omega)
  · intro h
    have w : x=y := by
      funext j
      by_cases t : j=21+↑i
      · rw [t,p _ (by omega),r _ (by omega),h]
      exact d _ t
    exact q (w.symm ▸ g)
  · intro z e
    exact (fixed a k z e).trans (iff_false_intro q)
  intro z e
  exact (fixed b k z e).trans (iff_true_intro g)


theorem edge (b : Primed y) (p : Prefix x y n)
    (s : ¬reports x (due k)) (g : reports (splice x y m) (due k))
    (l : m≤radius k) : Witness n k := by
  have order {r} (h : reports (splice x y r) (due k)) : n<r := by
    apply Nat.lt_of_not_ge
    intro le
    have e : splice x y r=x := by
      funext i
      unfold splice
      split
      · exact (p i (by omega)).symm
      rfl
    rw [e] at h
    exact s h
  induction m with
  | zero => have := order g;omega
  | succ m ih =>
    by_cases q : reports (splice x y m) (due k)
    · exact ih q (by omega)
    have u := order g
    apply witness ((agree x y m).prime b) ((agree x y (m+1)).prime b) q g
      (i:=m) (by omega) l
    intro j d
    unfold splice
    split <;> split <;> first | rfl | omega

theorem separate (b : Primed y) (p : Prefix x y n)
    (s : ¬reports x (due k)) (g : reports y (due k)) : Witness n k :=
  edge b p s ((robust b k _ (agree x y (radius k))).mpr g) (Nat.le_refl _)


theorem exclude (w : Window n) (f : Witness n k) : False := by
  obtain ⟨u,v,i,_,_,l,_,d,_,q,g⟩ := f
  have p : Prefix (code.row u) (code.row v) n := fun j m => d j (by omega)
  have r := w _ _ (ready _) (ready _) p (due k)
  exact (q _ (fun _ _ => rfl)).mp (r.mpr ((g _ (fun _ _ => rfl)).mpr trivial))

theorem noWitness (e : ¬∃k,Witness n k) : Window n := by
  have same {x y : Row} (b : Primed y) (p : Prefix x y n) (t : Nat)
      (g : reports y t) : reports x t := by
    obtain ⟨k,rfl,_⟩ := (exact t).mp ⟨_,b,g⟩
    exact Classical.byContradiction (fun s => e ⟨k,separate b p s g⟩)
  exact fun _ _ a b p t => ⟨same a p.symm t,same b p t⟩


theorem finite_iff : Unlimited ↔ ∀n,∃k,Witness n k := by
  constructor
  · intro h n
    exact Classical.byContradiction fun e => window_iff.mp ⟨n,noWitness e⟩ h
  intro h
  apply Classical.byContradiction
  intro u
  obtain ⟨n,w⟩ := window_iff.mpr u
  obtain ⟨_,f⟩ := h n
  exact exclude w f

theorem concrete : Witness 2501 1006 := by
  have h : 66<Chord.total true := by decide
  have g := Chord.baseline true
  have s : Chord.site true 66=2522 := by decide +kernel
  apply witness g.1 last.1 _ ((last.loss.2.1 _).mpr rfl)
    (i:=2501) (Nat.le_refl _) (by decide)
  · intro j t
    rw [master,Chord.flip,if_neg (by rw [s];exact t)]
  intro r
  exact (silent g.1).mpr (Chord.always g) ⟨_,r⟩

end Rule30.Quick.Stop.Free.Port.Span
