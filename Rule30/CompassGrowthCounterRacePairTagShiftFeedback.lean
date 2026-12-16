import Rule30.CompassGrowthCounterRacePairTagShiftPress

/-!
Insert or remove the generated zero before an arbitrarily long
continuation. The two changes act at the same stationary site
and restore all future rows of the opposite trajectory. Earlier
ticks are included in both detector assertions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Guard (splice)

def firstHit (r : Nat → Row) (t : Nat) :=
  detector.fires (r t) ∧ ∀u<t,¬detector.fires (r u)

variable {n k i t : Nat}

theorem switch (h : k≤n) (l : issue (2*block k)≤t) :
    add n (block k) t=run (wet n k) t ∧ remove n k t=run (dry n) t := by
  have a := (handoff h).2.2.2
  rw [add_after _ _ l,pressed,a.1,←run_add,Nat.add_sub_of_le l]
  dsimp only [remove]
  rw [splice,if_neg (by omega),a.2,←run_add,Nat.add_sub_of_le l]
  exact ⟨rfl,rfl⟩

theorem reversed (h : k≤n) :
    (∀t,¬detector.fires (add n (block k) t)) ∧
    firstHit (remove n k) (slot (4*block n)) := by
  have g : block k<2*block n := by unfold block;omega
  have e : issue (2*block k)<slot (4*block n) := by unfold issue slot;omega
  refine ⟨no_report g,?_,?_⟩
  · rw [(switch h (Nat.le_of_lt e)).2];exact (dry_first n).1
  intro t l
  by_cases b : issue (2*block k)≤t
  · rw [(switch h b).2];exact (dry_first n).2 _ l
  dsimp only [remove]
  rw [splice,if_pos (by omega)]
  exact wet_never h _

theorem later (h : k≤n) (l : 4*block k+2≤i) (g : i<8*block n) :
    (source (finite n) i).tape.head?=some (read (remove n k (date i))) ∧
    (source (extra n k) i).tape.head?=some (read (add n (block k) (date i))) := by
  have e := switch h (t:=date i) (by unfold date issue slot;omega)
  rw [e.1,e.2]
  exact ⟨(finite_exact (Nat.le_of_lt g)).head (finite_live g),
    (extra_exact h i).head (extra_live _ _ _)⟩

theorem generated (n : Nat) :
    let b := block n
    let m := 4*b
    let t := slot (2*b)+1
    let a := run (code.row (finite n)) (t+1)
    let v := run (code.row (extra n n)) (t+1)
    writes (finite n) m=full b ∧ writes (extra n n) m=full b ∧
    source (extra n n) (m+1)=cfg 1 (full b) ∧
    emitted (source (extra n n) (m+1))=[true,false] ∧
    source (finite n) (m+2)=cfg 2 (full b) ∧
    source (extra n n) (m+2)=cfg 2 (turn b) ∧
    a 11=false ∧ v 11=true ∧
    (∀i,i≠11 → a i=v i) ∧
    Growth.replace a 11 true=v ∧ Growth.replace v 11 false=a ∧
    (∀t,¬detector.fires (add n b t)) ∧
    firstHit (remove n n) (t+1+(22*b-2)) := by
  have a := collect n
  have q := consumed n
  have p := pending (Nat.le_refl n)
  dsimp only at a q p
  rw [show 2*block n-block n=block n by omega] at p
  obtain ⟨u,w,c,e,f⟩ := handoff (Nat.le_refl n)
  dsimp only
  rw [finite_row,extra_row (Nat.le_refl n),
    show slot (2*block n)+1+1+(22*block n-2)=slot (4*block n) by unfold slot block;omega]
  exact ⟨a.1,a.2.1,q.1,q.2.1,p.1,p.2,u,w,c,e,f,reversed (Nat.le_refl n)⟩

theorem late_options (n j : Nat) (l : j<block n) :
    let b := block n
    let r := b+j
    let m := 4*r+2
    let t := issue (2*r)
    let z := run (code.row (finite n)) t
    source (finite n) m=cfg 2 (full (b-j)) ∧
    z 11=false ∧ add n r t=Growth.replace z 11 true ∧
    detector.fires (run (code.row (finite n)) (slot (4*b))) ∧
    (∀u,¬detector.fires (add n r u)) := by
  have g := rescue (n:=n) (j:=block n+j) (by omega)
  dsimp only at g
  rw [show 2*block n-(block n+j)=block n-j by omega] at g
  dsimp only
  rw [finite_row]
  refine ⟨g.1,g.2.1,?_,(dry_first n).1,g.2.2.2.2.1⟩
  rw [add_after _ _ (Nat.le_refl _),Nat.sub_self,run]
  rfl

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
