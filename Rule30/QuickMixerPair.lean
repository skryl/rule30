import Rule30.QuickMixerLoad

/-!
Two autonomous samples with a real output instruction in between.
A comparison changes only the first computed bit and leaves the
second operand unchanged.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (packed Rail rewind)
open Lifetime (InBox change storeBit)

structure Test (z : Row) (a b c : Bool) : Prop where
  execution : Execution watch z
  initial : flag z 0=a
  first : input z 0=b
  answer : run z 54 7=Sampler.nor a b
  second : input z 1=c
  pair : flag z 2=(a || b || c)
  edit : ∀ v,
    let u := change (run z 54) v
    run u 30 7=v ∧ run u 103 10=c ∧ run u 192 7=(!v || c) ∧
    Execution (fun i => watch (i+1)) u

theorem shift (r : Rail) (d n : Nat) :
    rewind r Sampler.schedule (24+d) n=rewind r Sampler.rest d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [rewind,rewind,show 24+d+1=24+(d+1) by omega,ih];rfl

theorem adjust (r : Rail) (x : Nat) (w : Bool) :
    change (packed r x) w=packed r (storeBit x w) := by
  funext j
  by_cases neg : j≤0
  · rw [change,if_neg (by omega),packed,packed,if_pos neg,if_pos neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [Decade.east,change,Decade.east,Lifetime.stored_bit]
  split <;> split <;> first | rfl | omega

variable {r : Nat → Rail} (h : Wired watch r)

include h in
theorem preview (a b c : Bool) (x : Nat) :
    let z := seed (r 0) a b c x
    let y := Sampler.resume (payload a b c x)
    input z 0=b ∧ run z 54=setUp (r 1) (Sampler.word y 24) ∧
      run z 54 7=Sampler.nor a b := by
  obtain ⟨g,e,_⟩ := loaded a b c x
  have y := (prep g).2.1
  have w := (start (r 0) g).2.1
  have k := sample y
  let f := Sampler.resume (payload a b c x)
  have j : run (seed (r 0) a b c x) 30=Decade.start (r 1) Op.sample.schedule 54 f := by
    rw [seed,w,h 0]
    rfl
  have n : run (seed (r 0) a b c x) 54=setUp (r 1) (Sampler.word f 24) := by
    rw [show 54=30+24 by decide,run_add,j,k.legal.run _ _ (by decide)]
    change packed (rewind (r 1) Sampler.schedule (24+0) 30) _=_
    rw [shift]
    rfl
  refine ⟨?_,n,?_⟩
  · change run (seed (r 0) a b c x) (30+19) 10=b
    rw [run_add,j,k.legal.run _ _ (by decide)]
    exact e
  dsimp only
  rw [n]
  exact (Sampler.word_gate y).2.2.trans (congrArg (Sampler.nor a) e)

include h in
theorem repeat_input {a : Bool} {x : Nat} (g : InBox x (Sampler.rear a 0)) :
    run (setUp (r 1) x) 103 10=Sampler.operand (carry .emit (Sampler.resume x)) := by
  have y := (prep g).2.1
  have w := (start (r 1) g).2.1
  have j : run (setUp (r 1) x) 30=Decade.start (r 2) Op.emit.schedule 54 (Sampler.resume x) := by
    rw [w,h 1]
    rfl
  rw [show 103=30+(54+19) by decide,run_add,j,run_add,(emit y).legal.final,h 2]
  change run (Decade.start (r 3) Op.sample.schedule 54 (carry .emit (Sampler.resume x))) 19 10=_
  rw [(sample (emit y).next).legal.run _ _ (by decide)]
  rfl

include h in
theorem test (a b c : Bool) (x : Nat) : Test (seed (r 0) a b c x) a b c := by
  obtain ⟨g,_,f⟩ := loaded a b c x
  obtain ⟨b1,y,d⟩ := preview h a b c x
  let z := seed (r 0) a b c x
  have m := execute h g
  have z0 : flag z 0=a := (start (r 0) g).2.2.1
  have t : Wired (fun i => watch (i+1)) (fun i => r (i+1)) := fun i => h (i+1)
  have e (v : Bool) :
      let u := change (run z 54) v
      run u 30 7=v ∧ run u 103 10=c ∧ run u 192 7=(!v || c) ∧
        Execution (fun i => watch (i+1)) u := by
    have l : InBox (Sampler.commit (payload a b c x) v) (Sampler.rear v 0) :=
      Sampler.merge (Sampler.checked (prep g).2.1 24 (by decide)).1 v
    have s : change (run z 54) v=setUp (r 1) (Sampler.commit (payload a b c x) v) := by
      rw [show z=seed (r 0) a b c x by rfl,y,setUp,setUp,adjust];rfl
    dsimp only
    rw [s]
    let u := setUp (r 1) (Sampler.commit (payload a b c x) v)
    have r1 : Execution (fun i => watch (i+1)) u := execute t l
    have r2 : value u 0=v := (start (r 1) l).2.2.1
    have r3 : fresh u 1=c := (repeat_input h l).trans (f v)
    refine ⟨r2,r3,?_,r1⟩
    change value u 3=_
    rw [r1.update 2,r1.update 1,r1.update 0,r2,r3]
    change (!Sampler.nor (!v) c)=_
    simp [Sampler.nor]
  have c1 : input z 1=c := by
    have w : change (run z 54) (run z 54 7)=run z 54 := by
      funext i
      rw [change]
      split
      · next q => rw [q]
      rfl
    have p := (e (run z 54 7)).2.1
    rw [w,←run_add] at p
    exact p
  refine ⟨m,z0,b1,d,c1,?_,e⟩
  change Execution watch z at m
  change input z 0=b at b1
  change flag z (1+1)=_
  rw [m.absorb,m.absorb,z0,b1,c1]

end Rule30.Quick.Seven.Mixer
