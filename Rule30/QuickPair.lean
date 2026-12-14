import Rule30.QuickPairData

/-!
The ordinary orbit carries NAND, g and h. The comparison starts
four ticks after the first transfer and changes at most site 2.
Both proofs identify samples by exact counts and absolute times.
-/
namespace Rule30.Quick.Return.Pair

theorem tested (g h : Fin 16) (a b v : Bool) : Checked g h a b v := by
  let x := seed g h a b
  let z := replace x v
  obtain ⟨e,u⟩ := verified h g a b v
  have r : Ready (resume z) := (e.1.replaced v).2.1.2
  have p := sound r u 0 (by decide)
  have q := sound r u 10 (by decide)
  have t := sound r u 11 (by decide)
  change check g h a v 0 (date x+8+due (resume z) 11) (output z 11)=true at t
  simp [check] at p q t
  have f : date x+4+atTime z 11=date x+8+due (resume z) 11 := by
    unfold atTime;omega
  refine ⟨e,⟨p,q,t.1.1⟩,?_⟩
  rw [f];exact ⟨t.1.2,t.2⟩

def Answers (u : Row) (n t : Nat) (g h : Fin 16) (a b : Bool) : Prop :=
  ∃ p q r : Nat, p<q ∧ q<r ∧ 172≤t+r ∧ t+r≤316 ∧
    Shows u n p (nand a b) ∧ Shows u (n+10) q (Program.value g a b) ∧
    Shows u (n+11) r (Program.value h a b)

theorem Shows.lt {u : Row} {i j t s : Nat} {a b : Bool}
    (p : Shows u i t a) (q : Shows u j s b) (l : i<j) : t<s := by
  have m := p.1
  have n := q.1
  by_cases e : t<s
  · exact e
  have a := count_add u s (t-s)
  rw [Nat.add_sub_of_le (by omega)] at a;omega

/-- Ordinary run. One-based transfers 1, 2, 12, 13 carry b, NAND, g, h. -/
theorem computer (g h : Fin 16) (a b : Bool) :
    let u := start (seed g h a b)
    run u 4 1=a ∧ run u 4 2=a ∧
    Shows u 0 (if a && !b then 12 else 20) b ∧ Answers u 1 0 g h a b := by
  let x := seed g h a b
  obtain ⟨⟨s,r,d,i⟩,⟨e,f,w⟩,l,hb⟩ := tested g h a b b
  have p := s.ordinary 0
  have q := s.ordinary 10
  have t := s.ordinary 11
  dsimp only at p q t
  rw [i,e] at p
  rw [i,f] at q
  rw [i,w] at t
  have z := s.first.2
  rw [i,d] at z
  refine ⟨?_,?_,z,_,_,_,Shows.lt p q (by decide),Shows.lt q t (by decide),?_,?_,p,q,t⟩
  · rw [s.entry.1];exact r
  · rw [s.entry.1];exact s.2.1.trans r
  · rw [Nat.zero_add];exact l
  · rw [Nat.zero_add];exact hb

/-- A second orbit changes only the captured bit v after the first read. -/
theorem diagnostic (g h : Fin 16) (a b v : Bool) :
    let x := seed g h a b
    let k := (if a && !b then 12 else 20)+4
    let u := put (run (start x) k) v
    run u 4 1=v ∧ run u 4 2=v ∧ Answers u 0 k g h a v := by
  let x := seed g h a b
  obtain ⟨⟨s,_,d,_⟩,⟨e,f,w⟩,l,hb⟩ := tested g h a b v
  obtain ⟨y,r,q⟩ := s.replaced v
  have p := s.comparison v 0
  have u := s.comparison v 10
  have t := s.comparison v 11
  dsimp only at p u t ⊢
  rw [e] at p
  rw [f] at u
  rw [w] at t
  rw [←d]
  refine ⟨?_,?_,_,_,_,Shows.lt p u (by decide),Shows.lt u t (by decide),l,hb,p,u,t⟩
  · rw [y,r.entry.1];exact q
  · rw [y,r.entry.1];exact r.2.1.trans q

end Rule30.Quick.Return.Pair
