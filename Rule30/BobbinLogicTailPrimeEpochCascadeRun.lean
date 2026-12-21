import Rule30.BobbinLogicTailPrimeEpochCascadeData

/-!
Extract a single program from the simultaneous calculation. Its
constituent gates act on the same running tape, independent of any
cells beyond the two operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade
open Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

variable {i w : Nat}

def PairLaw (i : Nat) (s t u : Tape) : Prop :=
  (t 0,t 1)=(!s 0,s 1 ^^ s 0) ∧
  t 29=(s 29 ^^ read i (s 0) (s 1)) ∧ t 30=s 30 ∧
  (u 0,u 1)=(!t 0,t 1 ^^ t 0) ∧
  u 29=t 29 ∧ u 30=(t 30 ^^ use i (t 0) (t 1) (t 29))

private theorem address (s : Tape) (j : Nat) :
    let t := age j s
    let u := age (j+1) s
    (u 0,u 1)=(!t 0,t 1 ^^ t 0) := by
  have c := law (age j s)
  dsimp only
  rw [Memory.step]
  exact congrArg (fun v : Bool × Bool × Bool × Bool => (v.1,v.2.1)) c

theorem Certified.run (c : Certified w) (h : i<4096) (a b : Bool) (s : Tape) :
    let t := install w i a b s
    PairLaw i t (age 1 t) (age 2 t) := by
  let t := install w i a b s
  let r := init w a b (s 0) (s 1)
  let x := batch 31 4096 clock.reverse r
  let v := batch 31 4096 clock.reverse x
  have ei : Same 31 (take 31 i r) (age 0 t) := installed h c.1 _ _ _
  have e : Same 31 (take 31 i x) (age 1 t) :=
    (batch_ok (by decide) h _ _).trans (fillLocalMany ei _)
  have f : Same 31 (take 31 i v) (age 2 t) := by
    rw [show 2=1+1 by rfl,Memory.step]
    exact (batch_ok (by decide) h _ _).trans (fillLocalMany e _)
  have g := c.2 a b (s 0) (s 1)
  have l : strip x 29=(literal (s 0) ^^^ stripe (number a b)) := g.1
  have m : strip x 30=literal (s 1) := g.2.1
  have n : strip v 29=strip x 29 := g.2.2.1
  have o : strip v 30=(literal (s 1) ^^^ choose (!a) (b ^^ a) (strip x 29)) := g.2.2.2
  let test := fun z : Nat => z.testBit (31*i)
  have ht := congrArg test l
  have hz := congrArg test m
  have hu := congrArg test n
  have hv := congrArg test o
  dsimp only [test] at ht hz hu hv
  have ng : number a b<12 := (show ∀a b,number a b<12 by decide) _ _
  rw [stripped h,Nat.testBit_xor,lit h,index h ng,e _ (by decide)] at ht
  rw [stripped h,lit h,e _ (by decide)] at hz
  rw [stripped h,stripped h,e _ (by decide),f _ (by decide)] at hu
  rw [stripped h,Nat.testBit_xor,lit h,chosen h,stripped h,e _ (by decide),f _ (by decide)] at hv
  have p : (age 1 t 0,age 1 t 1)=(!a,b ^^ a) := address t 0
  rw [←(Prod.mk.inj p).1,←(Prod.mk.inj p).2,←hz] at hv
  exact ⟨p,ht,hz,address t 1,hu,hv⟩

theorem cascade (i : Fin 4096) (a b : Bool) (s : Tape) :
    let t := install programs i.val a b s
    PairLaw i.val t (age 1 t) (age 2 t) :=
  checked.run i.isLt a b s

end Field.Pair.Prime.Epoch.Half.Memory.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
