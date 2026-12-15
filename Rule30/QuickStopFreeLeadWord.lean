import Rule30.QuickStopFreeLead

/-! A five-sample observation on a single column reads
both the first deviation and the propagation delay. -/
namespace Rule30.Quick.Stop.Free.Port.Lead

def signal (x : Row) (t : Nat) := decide (4≤t) &&
  (run x (t-4) 20 ^^ run x t 20) &&
  run x (t-3) 20 && run x (t-2) 20 && !run x (t-1) 20

def forecast (x : Row) (t : Nat) := t+(if run x t 20 then 35 else 27)

variable {x : Row} {k t : Nat}

private theorem absent (h : ∀ j≤t,pair (run x j) 19=rhythm j) : signal x t=false := by
  by_cases l : 4≤t
  · have e : ∀ i : Fin 11,
        (((rhythm i.val).2 ^^ (rhythm (i.val+4)).2) &&
          (rhythm (i.val+1)).2 && (rhythm (i.val+2)).2 && !(rhythm (i.val+3)).2)=false := by
      decide +kernel
    have v := e ⟨(t-4)%11,by omega⟩
    have q (i : Nat) (u : i≤t) : run x i 20=(rhythm i).2 := congrArg Prod.snd (h _ u)
    rw [signal,decide_eq_true l,Bool.true_and,q _ (by omega),q _ (by omega),
      q _ (by omega),q _ (by omega),q _ (by omega)]
    unfold rhythm at *
    simp only [Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
      show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
      show ((t-4)%11+4)%11=t%11 by omega] at v
    exact v
  simp [signal,l]

theorem word (a : Primed x) (g : First (issued x) k) :
    First (signal x) (date x k) ∧ forecast x (date x k)=arrival x k := by
  have y := timing a g
  have z : 4≤date x k := by omega
  have b : run x (date x k) 20=(!(rhythm (date x k)).2) :=
    congrArg Prod.snd (breakAt a g)
  have v (j : Nat) (l : j<date x k) : run x j 20=(rhythm j).2 :=
    congrArg Prod.snd (through a g.2 l)
  refine ⟨⟨?_,fun j l => absent (fun i m => through a g.2 (by omega))⟩,?_⟩
  · rw [signal,decide_eq_true z,b,v _ (by omega),v _ (by omega),v _ (by omega),v _ (by omega)]
    unfold rhythm
    rcases y with ⟨_,h,_⟩|⟨_,_,h,_⟩
    · rw [show (date x k-4)%11=1 by omega,show date x k%11=5 by omega,
        show (date x k-3)%11=2 by omega,show (date x k-2)%11=3 by omega,
        show (date x k-1)%11=4 by omega]
      decide
    rw [h];decide
  rw [forecast,b,rhythm]
  rcases y with ⟨_,h,r⟩|⟨_,_,h,r⟩
  · rw [show date x k%11=5 by omega,r];rfl
  rw [h,r];decide

theorem quiet (a : Primed x) (h : ∀ j,issued x j=false) (t : Nat) :
    pair (run x t) 19=rhythm t ∧ signal x t=false := by
  have y (u : Nat) : pair (run x u) 19=rhythm u := by
    apply through a (k:=u+1) (fun j _ => h j)
    unfold date;omega
  exact ⟨y t,absent (fun i _ => y i)⟩

theorem first (a : Primed x) :
    First (signal x) t ↔ ∃ k,First (issued x) k ∧ t=date x k := by
  constructor
  · intro g
    have b : ∃ j,issued x j=true := by
      apply Classical.byContradiction
      intro e
      have u (i : Nat) := Bool.eq_false_iff.mpr (show issued x i≠true from fun h => e ⟨i,h⟩)
      exact Bool.false_ne_true ((quiet a u t).2.symm.trans g.1)
    obtain ⟨k,y⟩ := earliest b
    have v := (word a y).1
    refine ⟨k,y,?_⟩
    have l : ¬t<date x k := fun h => Bool.false_ne_true ((v.2 t h).symm.trans g.1)
    have m : ¬date x k<t := fun h => Bool.false_ne_true ((g.2 _ h).symm.trans v.1)
    omega
  rintro ⟨_,y,rfl⟩
  exact (word a y).1

theorem detector (a : Primed x) (u : Nat) :
    reports x u ↔ ∃ t,First (signal x) t ∧ u=forecast x t := by
  rw [a.exact.2.2.2]
  constructor
  · rintro ⟨k,g,rfl⟩
    exact ⟨_,(word a g).1,(word a g).2.symm⟩
  rintro ⟨t,h,rfl⟩
  obtain ⟨k,g,rfl⟩ := (first a).mp h
  exact ⟨k,g,(word a g).2⟩

theorem equivalent (a : Primed x) :
    (¬restores x 19 ↔ ∃ t,signal x t=true) ∧
    (¬recovers x ↔ ∃ t,signal x t=true) := by
  by_cases b : ∃ k,issued x k=true
  · obtain ⟨k,g⟩ := earliest b
    have v : ∃ t,signal x t=true := ⟨_,(word a g).1.1⟩
    exact ⟨iff_of_true (permanent (Map.loss a g rfl) 16) v,iff_of_true (a.exact.1.mpr b) v⟩
  have m := quiet a (fun j => Bool.eq_false_iff.mpr (fun h => b ⟨j,h⟩))
  have e : ¬∃ t,signal x t=true := by
    rintro ⟨t,h⟩
    exact Bool.false_ne_true ((m t).2.symm.trans h)
  have y : restores x 19 := by
    refine ⟨0,fun u _ => ?_⟩
    rw [(m u).1,(m _).1,rhythm,rhythm,show (u+11)%11=u%11 by omega]
  exact ⟨iff_of_false (fun h => h y) e,iff_of_false (fun h => b (a.exact.1.mp h)) e⟩

end Rule30.Quick.Stop.Free.Port.Lead
