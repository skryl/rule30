import Rule30.BobbinStationSlots

/-!
Diagnostic copies of the same ordinary 11 trajectory differ at most at
two remote cells. Both the first joint answer and the unique decision
of the fixed all-tick detector follow the stored pair.
-/
namespace Rule30.Quad.Command.BobbinStation.Slots
open Stream (wire advance)
open Compact (Suffix)
open Fresh (assign)

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

def marked (n : Nat) (p q : Bool) : Row :=
  assign (assign (run (input n true true) 1088) 1081 p) 537 q

def route (n : Nat) (p q : Bool) (t : Nat) :=
  if t<1088 then run (input n true true) t else run (marked n p q) (t-1088)

private theorem short : front.length*272=1088 := by
  rw [front,List.length_take,count]
  decide

private theorem long : back.length*272=77248 := by rw [back,List.length_drop,count]

private theorem prep : script=front++back := (List.take_append_drop _ _).symm

private theorem clear : Op.erase∉back := by
  have h := clean
  rw [prep,List.mem_append] at h
  exact fun b => h (Or.inr b)

private theorem base (p q : Bool) : advance (Pair.entry true true) front =
    Pair.loadedWord .storage p q := by
  cases p <;> cases q <;> decide +kernel

variable (n : Nat) (p q : Bool)

theorem isolated :
    marked n p q 1081=p ∧ marked n p q 537=q ∧
    ∀ i, i≠1081 → i≠537 → marked n p q i=run (input n true true) 1088 i := by
  simp only [marked,assign]
  refine ⟨by simp,by simp,?_⟩
  intro i h k
  rw [if_neg k,if_neg h]

theorem real (t : Nat) : route n true true t=run (input n true true) t := by
  have a : marked n true true=run (input n true true) 1088 := by
    obtain ⟨_,_,p',q',_⟩ := inputs n true true
    funext i
    rw [marked,assign,assign]
    by_cases v : i=537
    · subst i
      simp [q']
    by_cases w : i=1081
    · subst i
      simp [p']
    rw [if_neg v,if_neg w]
  rw [route]
  split
  · rfl
  rw [a,←run_add,Nat.add_sub_of_le (by omega)]

private theorem valid :
    (∃ b, Input (marked n p q) (wire back (afterScript n)) b) ∧
    Suffix (marked n p q) 1 (Pair.register .storage p q) := by
  have h := BobbinStation.ready n true true
  rw [prep,Stream.linked] at h
  have s : Suffix (input n true true) 1 (Pair.entry true true) := (entry _ _).2
  obtain ⟨b,a⟩ := Stream.passage h
  have w := Stream.packed h s
  rw [short] at a
  rw [short,base p q] at w
  exact ⟨⟨b,Recall.keep (Recall.keep a (j:=1081) (by decide) p) (by decide) q⟩,
    Remote.suffix (Remote.suffix w 1080 p) 536 q⟩

private theorem returns :
    let a := advance (Pair.register .storage p q) (back.take 18)
    a.testBit 5=false ∧ a.testBit 6=Pair.nand p q := by
  cases p <;> cases q <;> decide +kernel

theorem joint :
    route n p q 5984 7=Pair.nand p q ∧ route n p q 5992 1=Pair.nand p q := by
  obtain ⟨⟨_,h⟩,s⟩ := valid n p q
  have split : back=back.take 18++Op.imply::back.drop 19 := by decide +kernel
  rw [split,Stream.linked,Stream.wire] at h
  have l : (back.take 18).length*272=4896 := by decide +kernel
  obtain ⟨b,g⟩ := Stream.passage h
  have w := Stream.packed h s
  rw [l] at g w
  have f : run (marked n p q) 4896 6=false := (w 5).symm.trans (returns p q).1
  have d : run (marked n p q) 4896 7=Pair.nand p q := (w 6).symm.trans (returns p q).2
  have z := g.data
  rw [f] at z
  have e : b=true := by simpa using z.symm
  subst b
  have c := g.run8.2
  rw [←run_add,d] at c
  rw [route,route,if_neg (by decide),if_neg (by decide)]
  rw [show 5984-1088=4896 by decide,show 5992-1088=4896+8 by decide]
  exact ⟨d,c⟩

theorem observes (t : Nat) :
    Pair.detector.fires (route n p q t) ↔ t=report n ∧ (p && q)=true := by
  rw [route]
  split
  · rw [BobbinStation.observes,report]
    omega
  obtain ⟨⟨b,h⟩,s⟩ := valid n p q
  have k := Stream.packed h s
  rw [long] at k
  have f : run (marked n p q) 77248 6=(p && q) := (k 5).symm.trans (flag p q)
  have x : Input (marked n p q) (supply (extend back n)) b := by
    rw [supply,extend,Stream.linked]
    exact h
  rw [exit x clear,long,f,report]
  exact and_congr (by omega) Iff.rfl

end Rule30.Quad.Command.BobbinStation.Slots
