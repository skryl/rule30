import Rule30.DoubleLiveRouteMuxWrite

/-!
One selected successor bit is the literal output of a physical
two-input test and a physical pair of alternative outputs. Either
operand edit or the selected program edit changes both later tests
and the sampled halt. Editing the unused alternative is silent.
-/
namespace Rule30.Two.Grid.Mux.Switch
open Double.Live
open Triple.Switch (machine start stop)

def row := installed (machine 2) 2 start
def normal := column row
def test (pin : Pin) := edited row 12 pin
private def cells := layout (machine 2) 2 1 1 (Mirror.place 2 0 2 2 start.pc)

private theorem valid : Fits row cells := prepare (machine 2) 2 start
private theorem hot : cells 12=⟨true,true,true,false⟩ := by
  simp only [cells,layout,unitAt,circuit,compile,Triple.bitAt,program,operands,
    length,span,Fork.width]
  decide +kernel

theorem control : run row 1242 4=false ∧ run row 1247 3=true := by
  have v := valid.select 12
  rw [hot] at v
  exact v

theorem single (pin : Pin) :
    test pin 12=(match pin with | .no => true | _ => false) ∧
      ∀ i, i≠12 → test pin i=normal i := by
  constructor
  · rw [test,valid.edited,edit,if_pos rfl,hot]
    cases pin <;> rfl
  intro i e
  rw [test,valid.edited,edit,if_neg e]
  exact (valid.select i).2.symm

theorem silent : test .no=normal := by
  funext i
  by_cases e : i=12
  · subst i
    exact (single .no).1.trans control.2.symm
  exact (single .no).2 _ e

private theorem header : normal 0=true ∧ normal 1=true ∧ normal 2=true := by
  have f (i : Nat) : normal i=(cells i).out := (valid.select i).2
  rw [f,f,f]
  simp only [cells,layout,unitAt,circuit,compile,Triple.bitAt,program,operands,
    length,span,Fork.width]
  decide +kernel

private theorem scatter_edit (pin : Pin) (u : pin≠.no) (r : Nat) :
    scatter (test pin) r=if r=51 then false else scatter normal r := by
  have e : test pin 12=false := by
    cases pin <;> first | contradiction | exact (single _).1
  have g := (single pin).2
  obtain ⟨a,b,c⟩ := header
  rw [scatter,g _ (by decide),g _ (by decide),g _ (by decide),scatter,a,b,c]
  simp only [if_true,show Triple.pair true true=3 by rfl]
  by_cases f : r=51
  · subst r
    simp [e]
  rw [if_neg f]
  by_cases h : r%4=3
  · rw [g _ (show r/4≠12 by omega)]
  rw [if_neg h,if_neg h]

theorem equivalent (pin : Pin) (u : pin≠.no) :
    expand 2 (test pin)=Triple.Switch.test .permit := by
  have old : expand 2 normal=Triple.Switch.normal := expand_eq (machine 2) 2 start
  have width : Triple.length 2=76 := by rw [Triple.length,span,Fork.width]
  have size : length 2=19 := by rw [length,span,Fork.width]
  obtain ⟨_,f,e⟩ := Triple.Switch.single .permit
  funext n
  by_cases l : n<76
  · have aux (a : Train) : expand 2 a n=scatter a n := by
      rw [expand,width,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]
      have k : block 2 a 0=a := by funext i;simp [block,drop]
      rw [k]
    rw [aux,scatter_edit _ u,← aux normal,old]
    by_cases q : n=51
    · subst n;rw [if_pos rfl,f]
    rw [if_neg q,e _ q]
  rw [e n (by omega),← old,expand,expand,width]
  have block_eq : block 2 (test pin) (n/76)=block 2 normal (n/76) := by
    funext i
    rw [block,block,drop,drop,size]
    exact (single pin).2 _ (by omega)
  rw [block_eq]

private theorem tags (pin : Pin) (u : pin≠.no) {t n : Nat}
    (r : Visit 2 (test pin) t n) :
    Triple.block 2 (expand 2 (test pin)) n 0=true := by
  unfold Visit at r
  rw [equivalent pin u] at r ⊢
  obtain ⟨i,j,w,v,f,g⟩ := Triple.Switch.redirected .permit
  have l := v.limit g.last r
  rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl|rfl|rfl
  · rw [r.unique .start,Triple.block_zero,← equivalent pin u,expand,
      Nat.zero_div,Nat.zero_mod,scatter_zero]
    simpa [block,drop] using ((single pin).2 0 (by decide)).trans header.1
  · rw [r.unique w]
    exact Mux.tag f (by decide)
  rw [r.unique v]
  exact Mux.tag g (by decide)

theorem no_halt (pin : Pin) (u : pin≠.no) : ¬sampled 2 (test pin) := by
  rintro ⟨t,n,r,h⟩
  have q : Triple.field (Triple.block 2 (expand 2 (test pin)) n) 2=true :=
    (field _ _ _ (tags pin u r) (by unfold span;omega)).trans h
  unfold Visit at r
  rw [equivalent pin u] at q r
  exact Triple.Switch.no_halt .permit ⟨t,n,r,q⟩

theorem steering (pin : Pin) (u : pin≠.no) :
    sampled 2 normal ∧ ¬sampled 2 (test pin) ∧
    ∃ i j, Visit 2 normal 2 i ∧ Visit 2 (test pin) 2 j ∧
      ∀ k<3, block 2 normal i (k+1)=decide (k=2) ∧
        block 2 (test pin) j (k+1)=decide (k≠2) := by
  obtain ⟨_,_,i,j,v,w,_,_,f⟩ := Triple.Switch.steering .permit
  have r : Visit 2 normal 2 i := (visit_iff (machine 2) 2 start _ _).mpr v
  have s : Visit 2 (test pin) 2 j := by rw [Visit,equivalent pin u];exact w
  have signals (k : Nat) (l : k<3) :
      block 2 normal i (k+1)=decide (k=2) ∧
      block 2 (test pin) j (k+1)=decide (k≠2) := by
    have d := field 2 _ j (tags pin u s) (by unfold span;omega : k<span 2)
    rw [equivalent pin u] at d
    exact ⟨(direct (p:=machine 2) (h:=2) (s:=start) r
      (by unfold span;omega : k<span 2)).symm.trans (f k l).1,d.symm.trans (f k l).2⟩
  exact ⟨⟨2,i,r,(signals 2 (by decide)).1⟩,no_halt pin u,i,j,r,s,signals⟩

end Rule30.Two.Grid.Mux.Switch
