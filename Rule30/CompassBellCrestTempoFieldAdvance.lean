import Rule30.CompassBellCrestTempoFieldInput

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field

variable {x : Row} {j : Int}

theorem Run.update (p : Run x j) :
    ∃k<128,Field.address (run x 8) (j-1)=output (Field.address x j) k := by
  obtain ⟨u,r,v⟩ := Restart.packed x j 7
  obtain ⟨k,l,w⟩ := Restart.packed x (j+7) 7
  refine ⟨k,l,?_⟩
  rw [p.address v r]
  have f : Strip x (j+7-↑(7:Nat)) 7 u := by rw [show j+7-↑(7:Nat)=j by omega];exact v
  have b := Pace.join f w r
  rw [show j+7-↑(7:Nat)=j by omega] at b
  have a := Pace.join (l:=9) p.1.last b (by decide)
  have z (t : Nat) : Strip (Ruler.frame x t) (j-9) (23-2*t)
      (Pace.roll (2^9*(2^7*k+u)+packet) t) := by
    induction t with
    | zero => rw [Ruler.origin];exact a
    | succ t ih =>
      rw [show 23-2*(t+1)=23-2*t-2 by omega]
      exact ih.next
  have g := (z 8).trim (m:=7) (q:=output u k) (by decide) rfl
  apply p.1.restored.address _ (Nat.mod_lt _ (by decide))
  intro i hi
  have h := g i hi
  rwa [Ruler.frame,show j-9+↑i+↑(8:Nat)=j-1+↑i by omega] at h

theorem Run.pair (p : Run x j) (g : ¬Field.reads x j) (h : ¬Field.reads (run x 8) (j-1)) :
    last (Field.address x j)=false ∧ last (Field.address (run x 8) (j-1))=true := by
  obtain ⟨k,l,u⟩ := p.update
  obtain ⟨v,r,w⟩ := Restart.packed x j 7
  rw [p.reads,p.address w r,Bool.not_eq_false] at g
  rw [p.1.restored.reads,u,p.address w r,Bool.not_eq_false] at h
  rw [u,p.address w r]
  exact checkedNext ⟨v,r⟩ g ⟨k,l⟩ h

theorem Run.three (p : Run x j) :
    Field.reads x j ∨ Field.reads (run x 8) (j-1) ∨ Field.reads (run (run x 8) 8) (j-1-1) := by
  by_cases a : Field.reads x j
  · exact Or.inl a
  by_cases b : Field.reads (run x 8) (j-1)
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr ?_)
  apply Classical.byContradiction
  intro c
  have e := (p.pair a b).2
  rw [(p.1.restored.pair b c).1] at e
  contradiction

theorem recurring (w : Restart.Bits) (n : Nat) :
    ∃k,n≤k ∧ k≤n+2 ∧ Field.reads (stage w k) (site k) := by
  have z (k : Nat) : stage w (k+1)=run (stage w k) 8 := by
    rw [stage,stage,Nat.mul_succ,run_add]
  have f (k : Nat) : site (k+1)=site k-1 := by unfold site;omega
  rcases (prepared w n).1.three with a|b|c
  · exact ⟨n,Nat.le_refl _,by omega,a⟩
  · exact ⟨n+1,by omega,by omega,by rw [z,f];exact b⟩
  exact ⟨n+2,by omega,by omega,by rw [z,z,f,f];exact c⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
