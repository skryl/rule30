import Rule30.CompassGrowthCounterRacePairTagNandVetoControl

/-!
The NAND wire has a raw, one-site continuation. On either
positive first bit the next whole row after overwriting NAND is
exactly the original next row with the AND cell overwritten.
This identity applies again at the late copy on the return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Center.Reverse (word)
open Guard (splice)

variable {z : Row} {j : Int}

theorem route (l : z (j-1)=true) (r : z (j+1)=true) (v : Bool) :
    step (Growth.replace z j v)=Growth.replace (step z) (j+1) (!v) := by
  funext i
  by_cases e : i=j+1
  · subst i
    rw [Growth.replace,if_pos rfl,step,Int.add_sub_cancel,
      Growth.replace,if_pos rfl,Growth.replace,if_neg (by omega),r]
    simp [localRule]
  rw [Growth.replace,if_neg e,step,step]
  by_cases m : i=j-1
  · subst i
    rw [Int.sub_add_cancel,Growth.replace,if_neg (by omega),Growth.replace,if_neg (by omega),l]
    simp [localRule]
  by_cases u : i=j
  · subst i
    rw [Growth.replace,if_neg (by omega),Growth.replace,if_pos rfl,Growth.replace,
      if_neg (by omega),r]
    simp [localRule]
  simp only [Growth.replace,if_neg (show i-1≠j by omega),if_neg u,if_neg (show i+1≠j by omega)]

theorem links (n : Nat) (y v : Bool) :
    let a := run (panel n y) 2
    let b := run (panel n y) 9
    step (Growth.replace a 9 v)=Growth.replace (step a) 10 (!v) ∧
    step (Growth.replace b 8 v)=Growth.replace (step b) 9 (!v) := by
  have g := initial n y
  have p := (g.nand true).2.2.1
  have q := (circuit n true y).2.2.2.2.2.2.1
  rw [g.same] at p q
  have p' : run (panel n y) 2 8=true := by
    rw [run,run,run];exact p
  refine ⟨route (j:=9) (z:=run (panel n y) 2) p' q v,?_⟩
  cases y
  · apply route (j:=8) (z:=run (panel n false) 9)
    · rw [cold_sample _ _ _ (by decide) (by decide)];decide +kernel
    rw [cold_sample _ _ _ (by decide) (by decide)];decide +kernel
  have a : Cancel.Held (run (panel n true) 9) 7 := (initial n true).live rfl 9
  have f := (by decide +kernel : ∀i : Fin 512,(Cancel.limit 7).testBit i.val=true →
    i.val.testBit 1=true ∧ i.val.testBit 3=true) ⟨word _ _ 9,Center.Reverse.short ..⟩ a.2
  dsimp only at f
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at f
  exact route (j:=8) (z:=run (panel n true) 9) f.1 f.2 v

theorem equal_future (n t : Nat) :
    run (raised n .nand) (t+1)=run (raised n .and) t ∧
    run (raised n .returnNand) (t+1)=run (raised n .returnAnd) t := by
  rw [Nat.add_comm,run_add,run_add _ 1 t]
  constructor
  · exact congrArg (fun z => run z t) (links n false false).1
  exact congrArg (fun z => run z t) (links n false false).2

private theorem fork (n : Nat) :
    let z := raised n .nand
    run z 1 10=true ∧ run z 3 8=false ∧ run z 3 11=false := by
  have f : word (raised n .nand) 5 10=word (change .nand (narrow 2)) 5 10 := by
    apply Center.words_equal
    intro i h
    rw [raised,change,change,Growth.replace,Growth.replace,stopped,
      show Pin.nand.time=2 by rfl,cold_sample _ _ _ (by omega) (by omega)]
  dsimp only
  rw [packed f (by decide) (by decide),packed f (by decide) (by decide),
    packed f (by decide) (by decide)]
  decide +kernel

theorem output_change (n : Nat) :
    let u := original n false (tick n+1)
    let a := stopped n .nand
    let b := raised n .nand
    a 9=true ∧ b 9=false ∧ (∀i,i≠9 → b i=a i) ∧
    readC a=false ∧ readC b=false ∧
    cWord u a=[false] ∧ cWord u b=[false,true,true] ∧
    run a 1 10=false ∧ run b 1 10=true ∧
    run a 3 8=true ∧ run b 3 8=false ∧
    run a 3 11=true ∧ run b 3 11=false := by
  obtain ⟨a,b,e,_⟩ := latch n .nand
  have u : original n false (tick n+1) 6=true := by
    rw [old,cold_sample _ _ _ (by decide) (by decide)];decide +kernel
  have v : stopped n .nand 8=true := by
    rw [stopped,cold_sample _ _ _ (by decide) (by decide)];decide +kernel
  have d := e 8 (by decide)
  have f : run (stopped n .nand) 1 10=false ∧ run (stopped n .nand) 3 8=true ∧
      run (stopped n .nand) 3 11=true := by
    rw [stopped,←run_add,←run_add,cold_sample _ _ _ (by decide) (by decide),
      cold_sample _ _ _ (by decide) (by decide),cold_sample _ _ _ (by decide) (by decide)]
    decide +kernel
  have k := fork n
  change stopped n .nand 9=true at a
  change raised n .nand 9=false at b
  change raised n .nand 8=stopped n .nand 8 at d
  dsimp only
  refine ⟨a,b,e,?_,?_,?_,?_,f.1,k.1,f.2.1,k.2.1,f.2.2,k.2.2⟩ <;>
    simp [readC,cWord,d,v,u,a,b]

theorem decision (n : Nat) (y : Bool) :
    let z := original n y (tick n+9)
    z 8=(!y) ∧ run z 1 9=y ∧
    step (pointIn z y)=Growth.replace (step z) 9 (!y) := by
  rw [old]
  have p := (circuit n true y).2.2.2.2.2.2.2.2.2.2.2.2
  rw [(initial n y).same,Bool.true_and] at p
  have f := (links n y y).2
  refine ⟨p,?_,f⟩
  have h := (links n y (!y)).2
  have g : Growth.replace (run (panel n y) 9) 8 (!y)=run (panel n y) 9 := by
    funext i
    rw [Growth.replace]
    split
    · rename_i e;rw [e,p]
    rfl
  rw [g] at h
  have e := congrFun h 9
  rw [Growth.replace,if_pos (by decide),Bool.not_not] at e
  rw [run,run]
  exact e

theorem two_way (n : Nat) (j : Nat) :
    let d := tick n+9
    let a := continueAt n .returnNand
    let b := finishAt n
    (a d 8=false ∧ b d 8=true) ∧
    (∀i,i≠8 → a d i=original n false d i ∧ b d i=original n true d i) ∧
    (∀t,¬high a t ∧ ¬Queue.Flare.lit (a t)) ∧
    Feed (a (tick n+11+11*j)) ∧ Drop (a (tick n+11+11*j)) ∧
    aWord (b (tick n+11))=[] ∧ firstColumn b (tick n+24) ∧ firstSpatial b (tick n+28) := by
  obtain ⟨_,u,v,_⟩ := latch n .returnNand
  have h := hot n
  have g := rearm n .returnNand j
  have f : continueAt n .returnNand (tick n+9)=raised n .returnNand := by
    rw [continueAt,splice,show Pin.returnNand.time=9 by rfl,if_neg (by omega),Nat.sub_self,run]
  have e : finishAt n (tick n+9)=pointIn (run (panel n true) 9) true := by
    rw [finishAt,splice,if_neg (by omega),Nat.sub_self,run]
  dsimp only
  refine ⟨⟨by rw [f];exact u,by rw [e];exact h.high⟩,?_,
    fun t => ⟨(on n _ t).1,(on n _ t).2.1⟩,g.2.1,g.2.2,off n⟩
  intro i a
  rw [f,e,old,old]
  exact ⟨v i a,h.only i a⟩

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
