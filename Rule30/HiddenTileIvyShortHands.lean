import Rule30.HiddenTileIvyShortPhase

/-! The two informative phases are complementary, with both directed changes per three turns. -/
namespace Rule30.HiddenTile.Ivy.Short
open Willow (Slot older)
open Twig (rhythm state)
open Rotor.Front.Pair.Compass (bit)

variable {x : Row} {i : Slot} {t u q k d : Nat}

def start := Willow.pair true false

theorem hands (g : Ready x rhythm start) (k : Nat) :
    run x (period*k+24483) 0=decide (k%3≠2) ∧
    run x (period*k+24517) 0=decide (k%3=2) := by
  have a : ∀i : Slot,wave i 31=older i ∧ wave i 65=(!older i) := by decide +kernel
  rw [show period*k+24483=period*k+gate+31 by unfold gate;omega,
    show period*k+24517=period*k+gate+65 by unfold gate;omega,
    g.waveAt _ _ (by decide),g.waveAt _ _ (by decide),(a _).1,(a _).2,start,Twig.pattern]
  simp

theorem turns (g : Ready x rhythm i) (h : d%3=0) (t : Nat) :
    run x t 0=run x (t+period*d) 0 := by
  let k := t/period
  let r := t%period
  have c : Clock (run x) (state rhythm 0 i) := Ready.clock (m:=Twig.rotate) g
  have p : state rhythm 0 i (k+d)=state rhythm 0 i k := by
    rw [Twig.reduced _ _ (k+d),show (k+d)%3=k%3 by omega,←Twig.reduced]

  have l := c k (k+d) r (Nat.mod_lt _ (by decide))
  have e : period*k+r=t := Nat.div_add_mod t _
  rw [e,show period*(k+d)+r=t+period*d by unfold period at *;omega,p] at l
  exact Classical.byContradiction fun m => (by simpa [differs] using l.mp m)

theorem swing (a b : Bool) (e : a≠b) (l : d%3≠0) (n : Nat) :
    ∃k,n≤k ∧ decide (k%3≠2)=a ∧ decide ((k+d)%3≠2)=b := by
  cases a <;> cases b
  · contradiction
  · exact ⟨3*n+2,by omega,decide_eq_false (by omega),decide_eq_true (by omega)⟩
  · exact ⟨3*n+2-d%3,by omega,decide_eq_true (by omega),decide_eq_false (by omega)⟩
  contradiction


def Occurs (x : Row) (d : Nat) (a b : Bool) (n t : Nat) :=
  n≤t ∧ run x t 0=a ∧ run x (t+d) 0=b

theorem twice (g : Ready x rhythm start) (a b : Bool) (e : a≠b) (l : d%3≠0) (n : Nat) :
    ∃t u,Occurs x (period*d) a b n t ∧ Occurs x (period*d) a b n u ∧
      t%period≠u%period := by
  obtain ⟨p,h,j,m⟩ := swing a b e l n
  obtain ⟨q,i,z,w⟩ := swing (!a) (!b) (by simp [e]) l n
  refine ⟨period*p+24483,period*q+24517,⟨by unfold period;omega,(hands g p).1.trans j,?_⟩,
    ⟨by unfold period;omega,?_,?_⟩,by unfold period;omega⟩
  · rw [show period*p+24483+period*d=period*(p+d)+24483 by unfold period;omega,
      (hands g (p+d)).1,m]
  · rw [(hands g q).2]
    simpa using congrArg Bool.not z
  · rw [show period*q+24517+period*d=period*(q+d)+24517 by unfold period;omega,
      (hands g (q+d)).2]
    simpa using congrArg Bool.not w


theorem alternatives (g : Ready x rhythm start) (d n t : Nat) :
    let a := run x t 0
    let b := run x (t+d) 0
    Both x d a b ∨ ∃j u,Occurs x d a b n j ∧ Occurs x d a b n u ∧
      j%period≠u%period := by
  by_cases h : d%period=0
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    dsimp only
    by_cases e : run x t 0=run x (t+period*m) 0
    · exact Or.inl (by rw [←e];exact aligned g _ _)
    exact Or.inr (twice g _ _ e (fun l => e (turns g l t)) n)
  exact Or.inl (shifted g _ _ h)

end Rule30.HiddenTile.Ivy.Short
