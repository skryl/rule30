import Rule30.DoubleTapePentRadixTripleEdit

/-! At the first high opcode bit the ordinary one-letter CTS inputs
0 and 1 differ at just one physical site. Their first transition has
9,295 ticks left. The nonempty case then follows the original loop. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag.Head
open Hub (replace)

def first (x : Row) (b : Bool) := changed x b
def Entry (c : CTS.Config program) (z : Row) :=
  ∃x b,Live x ∧ z=first x b ∧ c=CTS.initial program [b]

variable {x : Row}

theorem same (g : Live x) : first x true=run x 60242 :=
  (g.source 0).round.one.same

theorem one (x : Row) (j : Int) : first x true j≠first x false j ↔ j=4289 := by
  by_cases a : j=4289 <;> simp [first,changed,replace,a]

theorem issueBit {z : Int} {i : Value} {y : Row}
    (g : Commands.Slot x z y i) (b : Bool) :
    Commands.Issued (replace x z b) z y b := by
  have h := Opcode.Active.code g b
  have e : replace (Fir.view x (z+1)) (-1) b=Fir.view (replace x z b) (z+1) := by
    funext j
    simp only [replace,Fir.view,show z+1+j=z ↔ j= -1 by omega]
  rw [e] at h
  refine ⟨by simp [replace],?_,h⟩
  have a := (Routing.Op.readied (shielded (Opcode.key_safe b)) (y:=Opcode.terminal y) h).1
  intro j l
  have u := a j l
  change (Opcode.key b).testBit j=Fir.view (replace x z b) (z+1) (-↑(19:Nat)+↑j) at u
  rw [u,Fir.view]
  congr 1
  omega

theorem issued (g : Live x) (b : Bool) :
    Commands.Issued (first x b) 4289
      (link (link (tapeA issue (Station.deck (stream rules) 1)))) b := by
  have h := issueBit (g.source 0).round.one b
  rw [phase0] at h
  exact h

theorem short (g : Live x) (b : Bool) :
    Ready (run (first x b) 9295) rules 1 (launch b) := by
  cases b <;> exact g.branch 0 _

theorem accepted (g : Live x) : Alarm (first x false) 10260 := g.alarm 0 .head

theorem silent (g : Live x) : Quiet (first x true) := by
  rw [same g]
  exact g.quiet _

def switched : Simulation (@CTS.next program) (@CTS.halted program) detector where
  Rel c z := Entry c z ∨ simulation.Rel c z ∨ (CTS.halted c ∧ detector.fires (run z 965))
  finish := by
    rintro _ _ (⟨x,b,g,rfl,rfl⟩|a|⟨_,s⟩) h
    · cases h
    · exact simulation.finish a h
    exact ⟨965,s⟩
  advance := by
    rintro _ _ (⟨x,b,g,rfl,rfl⟩|a|⟨u,_⟩) h
    · refine ⟨9295,by decide,?_,?_⟩
      · cases b
        · exact .inr (.inr ⟨rfl,(Station.Ready.round (short g false)).shows⟩)
        apply Or.inr
        apply Or.inl
        refine ⟨0,x,1,g,rfl,?_⟩
        rw [same g,←run_add]
        rfl
      intro t l f
      exact Station.Ready.before (short g b) (by decide) l (confirmed f)
    · obtain ⟨r,l,u,q⟩ := simulation.advance a h
      exact ⟨r,l,.inr (.inl u),q⟩
    exact (h u).elim

theorem correct (g : Live x) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program [b]) ↔ detector.eventually (first x b) :=
  switched.correct (.inl ⟨x,b,g,rfl,rfl⟩)

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag.Head
