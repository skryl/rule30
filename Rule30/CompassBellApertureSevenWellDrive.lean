import Rule30.CompassBellApertureSevenWellEpoch

/-!
Inside a slot the board computes every clocked update.
One ticket starts at tick 28. The two reloads complete at
ticks 280 and 560.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well

def phaseAt (d : Nat) : Time := ⟨d%560,by omega⟩

theorem phaseNext (d : Nat) : phaseAt d+1=phaseAt (d+1) := by
  apply Fin.ext
  rw [Fin.val_add,show (1:Time).val=1 by rfl]
  simp only [phaseAt,Nat.mod_add_mod]

theorem clockAt (d : Nat) : Seven.clock (phaseAt d).val=Seven.clock d := by
  simp only [phaseAt,Seven.clock,show d%560%7=d%7 by omega]

theorem steering {j x : Nat} (h : ¬alarm.fires (Seven.state j x)) :
    Rule30.step (Seven.state j x)=Seven.state (j+1) (updated (phaseAt j) x) := by
  rw [updated,clockAt]
  apply Seven.one
  intro u
  exact Bool.eq_false_iff.mpr fun w => h ((Watched.alarm_iff _).mpr
    ⟨by rw [center,Seven.clock,u];rfl,(edge j x).trans w⟩)

def clear (t : Time) := probe t=false ∧ reload t=false

variable {σ : Scheme} {age n d x y : Nat} {a : Config σ}

theorem Ready.quiet (p : Ready σ age (phaseAt d) x a) (g : Gap (row x) (n+1) (row y))
    (z : d%7=0) (h : ∀ i<n,clear (phaseAt (d+i))) :
    ∃ c v, Journey σ none a c ∧ Ready σ (age+n) (phaseAt (d+n)) v c ∧
      run (row x) n=Seven.state (d+n) v := by
  suffices f : ∀ j≤n,∃ c v, Journey σ none a c ∧ Ready σ (age+j) (phaseAt (d+j)) v c ∧
      run (row x) j=Seven.state (d+j) v from f _ (Nat.le_refl _)
  intro j u
  induction j with
  | zero =>
    refine ⟨a,x,⟨0,.nil _⟩,p,?_⟩
    rw [run,Nat.add_zero]
    funext i
    simp [row,Seven.state,wall,z]
  | succ j ih =>
    obtain ⟨c,v,l,w,f⟩ := ih (by omega)
    obtain ⟨b,e,k⟩ := w.advance false
    obtain ⟨r,t⟩ := h j u
    rw [event,if_neg (by rw [r];decide)] at e
    rw [amended,if_neg (by rw [t];decide),edit,if_neg (by simp),phaseNext] at k
    rw [←Nat.add_assoc,←Nat.add_assoc]
    refine ⟨_,_,e.pre l,k,?_⟩
    have q := g.silent j (by omega)
    rw [f] at q
    rw [run,f,steering q]

theorem Ready.drive (p : Ready σ age (phaseAt d) x a) (g : Gap (row x) (n+1) (row y))
    (z : d%7=0) (h : ∀ i<n,clear (phaseAt (d+i))) (e : Bool) :
    ∃ c, Journey σ (event (phaseAt (d+n)) e y) a c ∧
      Ready σ (age+n+1) (phaseAt (d+n+1)) (amended σ.gate (phaseAt (d+n)) e y) c := by
  obtain ⟨c,v,l,w,f⟩ := p.quiet g z h
  have q := g.silent n (by omega)
  rw [f] at q
  have u := g.eq
  rw [run,f,steering q] at u
  have m : updated (phaseAt (d+n)) v=y := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact (right _ _ i).symm.trans
      ((congrFun u (1+(i:Int))).trans (right 0 y i))
  obtain ⟨b,r,k⟩ := w.advance e
  rw [m,phaseNext] at k
  rw [m] at r
  exact ⟨_,r.pre l,k⟩

theorem Ready.probe (p : Ready σ age 0 x a) (g : Gap (row x) 28 (row y)) (e : Bool) :
    ∃ c, Exposure σ (y.testBit 73) e a c ∧ Ready σ (age+28) 28 (edit 27 e y) c :=
  Ready.drive (d:=0) (n:=27) p g (by decide)
    (by intro i u;simp only [clear,phaseAt,Well.probe,reload,Nat.mod_eq_of_lt (show 0+i<560 by omega),
      decide_eq_false_iff_not];constructor <;> omega) e

theorem Ready.resume (p : Ready σ age 28 x a) (g : Gap (row x) 252 (row y)) :
    ∃ c, Journey σ none a c ∧ Ready σ (age+252) 280 (pack σ.gate y) c :=
  Ready.drive (d:=28) (n:=251) p g (by decide)
    (by intro i u;simp only [clear,phaseAt,Well.probe,reload,Nat.mod_eq_of_lt (show 28+i<560 by omega),
      decide_eq_false_iff_not];constructor <;> omega) false

theorem Ready.returning (p : Ready σ age 280 x a) (g : Gap (row x) 280 (row y)) :
    ∃ c, Journey σ none a c ∧ Ready σ (age+280) 0 (pack Ripple.keep y) c :=
  Ready.drive (d:=280) (n:=279) p g (by decide)
    (by intro i u;simp only [clear,phaseAt,Well.probe,reload,Nat.mod_eq_of_lt (show 280+i<560 by omega),
      decide_eq_false_iff_not];constructor <;> omega) false

end Rule30.Watched.Control.Seven.Edge.Well
