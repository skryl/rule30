import Rule30.Quad.CommandPairGates

/-!
A continuous fixed-site detector watches the completed chain.
Its only possible report in the first program cycle is at tick
18768. All three ways to load the pair give exactly the same test.
-/
namespace Rule30.Quad.Command.Pair

def diagnostic (m : Mode) (p q : Bool) (t : Nat) :=
  if t<544 then observing (begin m p q) (write m p) t
  else if t<1088 then observing (middle m p q) (write m q) (t-544)
  else run (row m p q) (t-1088)

theorem natural (p q : Bool) (t : Nat) :
    diagnostic .natural p q t=run (initial p q) t := by
  rw [diagnostic]
  split
  · have a : write .natural p=begin .natural p q 7 := (readings .natural p q).1.symm
    rw [a,observed firstSlot (starts _ _ _).1]
    rfl
  split
  · have a : write .natural q=middle .natural p q 7 :=
      (readings .natural p q).2.2.2.2.1.symm
    rw [a,observed secondSlot (halfway _ _ _).1,recovered,←run_add,
      show 544+(t-544)=t by omega]
  rw [actual,←run_add,show 1088+(t-1088)=t by omega]

theorem quiet (m : Mode) (p q : Bool) (t : Nat) (ht : t<67*272) :
    detector.fires (run (row m p q) t) ↔ t=65*272 ∧ p=true ∧ q=true := by
  have h := (ready m p q).1
  have a := (chain m p q).2.2.2.2.2.2.1
  rw [detector,timed h]
  constructor
  · rintro ⟨n,e,o,v⟩
    have eq : n=65 := (unique ⟨n,by omega⟩).mp o
    subst n
    rw [a,nand] at v
    exact ⟨e,by simpa using v⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨65,rfl,(unique ⟨65,by decide⟩).mpr rfl,a⟩

theorem report (m : Mode) (p q : Bool) (t : Nat) (ht : t<19312) :
    detector.fires (diagnostic m p q t) ↔ t=18768 ∧ p=true ∧ q=true := by
  rw [diagnostic]
  split
  · rename_i a
    simp [silent firstSlot (starts m p q).1 _ t a,show t≠18768 by omega]
  split
  · simp [silent secondSlot (halfway m p q).1 _ (t-544) (by omega),
      show t≠18768 by omega]
  rw [quiet _ _ _ _ (by omega),show t-1088=65*272 ↔ t=18768 by omega]

theorem uneditedReport (p q : Bool) (t : Nat) (ht : t<19312) :
    detector.fires (run (initial p q) t) ↔ t=18768 ∧ p=true ∧ q=true :=
  by rw [←natural,report _ _ _ _ ht]

def summary (x : Row) (p q : Bool) :=
  x 7=p ∧ x 8=q ∧ run x 8 1=p ∧ run x 544 7=q ∧ run x 552 1=q ∧
  run x 1088 1081=p ∧ run x 1088 537=q ∧
  run x 5984 7=nand p q ∧ run x 5992 1=nand p q ∧
  run x 9792 7=(!p) ∧ run x 9800 1=(!p || q) ∧
  run x 13872 7=q ∧ run x 13880 1=(p || q) ∧
  run x 17952 7=p ∧ run x 17960 1=(!q || p) ∧
  run x 18496 7=(!q) ∧ run x 18504 1=nand p q ∧
  Input (run x 19312) P.wire true

theorem uneditedRun (p q : Bool) : summary (initial p q) p q := by
  have h := readings .natural p q
  rw [recovered] at h
  have e := atStart .natural p q
  rw [actual] at e
  have y := (readyAgain .natural p q).1
  rw [actual,←run_add] at y
  obtain ⟨_,a,b,c,d,f,_⟩ := uneditedChain p q
  simp only [computes,data,result,←run_add] at a b c d f
  have j := h.2.2.2.2.2.1
  rw [←run_add] at j
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,j,e.1,e.2,
    a.2.1,a.2.2,b.2.1,b.2.2,c.2.1,c.2.2,d.2.1,d.2.2,f.2.1,f.2.2,y⟩

end Rule30.Quad.Command.Pair
