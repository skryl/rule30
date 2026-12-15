import Rule30.QuickIslandsGroveEnabled

/-! Reverse one newly written register bit. Precisely the enabled
tests that would have failed now fire, even arbitrarily many
writes later. The control stream and incoming bits do not change. -/
namespace Rule30.Quick.Islands.Grove

def changeAt (D : Layout) (d : Nat) (w : Data) (i : Nat) := 240*write D d w i+60

def miss (w : Data) (i : Nat) := i<w.length ∧ cell w i=.test ∧ distance w i%10=0

private theorem flipped {p : Plan} {x : Row} {k : Nat} (a : invert p false (k+1) x) (t : Nat) :
    watch.fires (run x t) ↔
      ∃ j,k<j ∧ (p j).second=true ∧ (p j).report (reg p false j)=false ∧
        240*(k+1)+t=240*j+77 := by
  constructor
  · intro h
    have b := ((a (t/240)).2 (t%240) (by omega)).mp (by rwa [Nat.div_add_mod])
    exact ⟨_,by omega,b.1,b.2.1,by omega⟩
  rintro ⟨j,l,e,g,q⟩
  let n := j-(k+1)
  have b := (a n).2 77 (by decide)
  rw [show k+1+n=j by unfold n;omega,show 240*n+77=t by unfold n;omega] at b
  exact b.mpr ⟨e,g,rfl⟩

theorem diagnostic (D : Layout) (d : Nat) {w : Data} {i : Nat} (l : i<w.length) (t : Nat) :
    let c := changeAt D d w i
    let z := flip (run (D.install (coded d w)) c)
    watch.fires (run z t) ↔ ∃ j,i≤j ∧ miss w j ∧ c+t=fire D d w j := by
  have q := D.new_bit (coded d w) (write D d w i) (by rw [(lines _ _ l).1];rfl)
  dsimp only [changeAt]
  constructor
  · intro h
    have b : 180≤t := by
      apply Classical.byContradiction;intro g
      exact q.1 t (by omega) h
    obtain ⟨k,u,e,g,s⟩ := (flipped q.2 (t-180)).mp
      (by rw [←run_add,Nat.add_sub_of_le b];exact h)
    obtain ⟨j,a,c,rfl⟩ := (enabled _ _ _ _).mp e
    have n : ¬hit w j := fun v => by
      have f := (reports D d w j).mpr v
      rw [g] at f
      exact Bool.false_ne_true f
    have r := residue w j
    have f : distance w j%10≠5 := fun y => n ⟨a,c,y⟩
    exact ⟨j,(ordering _ _ _ _ _).mp u,⟨a,c,by omega⟩,by rw [date_test];omega⟩
  rintro ⟨j,u,⟨a,c,f⟩,s⟩
  rw [date_test] at s
  have p := (ordering D d w i j).mpr u
  have e : 180≤t := by omega
  rw [show t=180+(t-180) by omega,run_add,flipped q.2]
  refine ⟨_,p,(enabled _ _ _ _).mpr ⟨j,a,c,rfl⟩,?_,by omega⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have b := ((reports _ _ _ _).mp h).2.2
  omega

end Rule30.Quick.Islands.Grove
