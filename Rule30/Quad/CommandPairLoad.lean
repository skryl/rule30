import Rule30.Quad.CommandPairBits

/-!
The two initial bits appear at successive data launches. Setting
the first issued answer leaves the second data launch untouched
in the issue experiment. Both records have their literal values
at the storage tick. The two resets preserve the controller.
-/
namespace Rule30.Quad.Command.Pair
open Compact (Suffix)
open Fresh (assign)

variable (m : Mode) (p q : Bool)

theorem starts : Input (begin m p q) P.wire true ∧ Suffix (begin m p q) 1 (beginWord m p q) :=
  ⟨prepared _ _ _,suffix _ _ _⟩

theorem halfway : Input (middle m p q) Q.wire true ∧
    Suffix (middle m p q) 1 (middleWord m p q) :=
  (saved firstSlot (starts m p q).1 (starts m p q).2 (write m p)).2

theorem delivered : Input (loaded m p q) R.wire true ∧
    Suffix (loaded m p q) 1 (loadedWord m p q) :=
  (saved secondSlot (halfway m p q).1 (halfway m p q).2 (write m q)).2

theorem readings : begin m p q 7=source m p ∧ begin m p q 8=source m q ∧
    run (begin m p q) 8 1=source m p ∧
    run (written (begin m p q) (write m p)) 272 1=true ∧
    middle m p q 7=source m q ∧ run (middle m p q) 8 1=source m q ∧
    run (written (middle m p q) (write m q)) 272 1=true := by
  have a := pair (source m p) (source m q)
  have k : middle m p q 7=source m q :=
    ((halfway m p q).2 6).symm.trans (checked m p q).1
  exact ⟨a.1,a.2,(gate firstSlot (starts m p q).1).1.trans a.1,
    (saved firstSlot (starts m p q).1 (starts m p q).2 _).1,
    k,(gate secondSlot (halfway m p q).1).1.trans k,
    (saved secondSlot (halfway m p q).1 (halfway m p q).2 _).1⟩

theorem records : loaded m p q 1081=write m p ∧ loaded m p q 537=write m q := by
  have s := (delivered m p q).2
  have z := (checked m p q).2
  exact ⟨(s 1080).symm.trans z.1,(s 536).symm.trans z.2.1⟩

theorem ready : Input (row m p q) R.wire true ∧ Suffix (row m p q) 1 (register m p q) := by
  have z := delivered m p q
  exact ⟨Recall.keep (Recall.keep z.1 (j:=1081) (by decide) p) (by decide) q,
    Remote.suffix (Remote.suffix z.2 1080 p) 536 q⟩

theorem atStart : row m p q 1081=p ∧ row m p q 537=q := by
  simp [row,assign]

theorem intact (e : m≠Mode.storage) : row m p q=loaded m p q := by
  have z := records m p q
  rw [write,write,if_neg e,if_neg e] at z
  funext i
  rw [row,assign,assign]
  by_cases a : i=537
  · subst i
    simp [z.2]
  by_cases b : i=1081
  · subst i
    simp [z.1]
  rw [if_neg a,if_neg b]

theorem recovered : middle .natural p q=run (initial p q) 544 := by
  have a : write .natural p=begin .natural p q 7 := (readings .natural p q).1.symm
  rw [middle,a,unedited firstSlot (starts _ _ _).1]
  rfl

theorem actual : row .natural p q=run (initial p q) 1088 := by
  have a : write .natural q=middle .natural p q 7 := (readings .natural p q).2.2.2.2.1.symm
  rw [intact _ _ _ (by decide),loaded,a,unedited secondSlot (halfway _ _ _).1,recovered,←run_add]

theorem replaceBoth : row .storage p q=
    assign (assign (run (initial true true) 1088) 1081 p) 537 q := by
  rw [←actual,intact .natural true true (by decide)]
  rfl

theorem earlier : row .issue p q=bank (initial true true) p q := by
  rw [intact _ _ _ (by decide)]
  rfl

theorem replaceFirst (a b c : Bool) (n : p≠q) :
    Rightmost (row .issue p a) (row .issue q b) 1081 ∧
    Rightmost (row .issue c p) (row .issue c q) 537 := by
  rw [earlier,earlier,earlier,earlier]
  exact ⟨first _ n _ _,second _ _ n⟩

end Rule30.Quad.Command.Pair
