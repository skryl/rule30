import Rule30.BobbinLogicTailPrimeEpochCascadeBoard

/-!
Each address and program returns at a power of two independent of
the initial operands. At those actual visits the two commands act
again on the current operands. The ordinary intervening commands
are allowed to change both operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Cascade
open Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {i : Fin 4096} {a b : Bool} {s t : Tape}

theorem recode (h : Same 29 t (install programs i.val a b s)) :
    t=install programs i.val a b (drop t 29) := by
  funext j
  by_cases l : j<29
  · rw [h _ l,install,install,if_pos l,if_pos l]
  rw [install,if_neg (by omega),if_neg (by omega),if_neg l,drop,
    Nat.add_sub_of_le (by omega : 29≤j)]

theorem addressOnly (i : Fin 4096) (a b : Bool) (s t : Tape) :
    Same 29 (install programs i.val a b s) (install programs i.val a b t) := by
  intro j l
  rw [install,install,if_pos l,if_pos l]

theorem revisit (i : Fin 4096) (a b : Bool) :
    ∃k≤29, ∀s : Tape, ∀j,
      let x := row i.val a b s
      let u := 2^k*j
      Same 29 (data x u) (data x 0) ∧
      PairLaw i.val (data x u) (data x (u+1)) (data x (u+2)) := by
  let r := install programs i.val a b empty
  obtain ⟨k,l,p,_⟩ := periods r 29
  refine ⟨k,l,fun s j => ?_⟩
  let d := install programs i.val a b s
  have e : Same 29 (age (2^k*j) r) (age 0 r) := p.same.mpr (by simp)
  have g : Same 29 d r := addressOnly i a b s empty
  have h : Same 29 (age (2^k*j) d) d :=
    (g.later _).trans (e.trans (g.later 0).symm)
  have c : PairLaw i.val (age (2^k*j) d) (age 1 (age (2^k*j) d))
      (age 2 (age (2^k*j) d)) := by
    rw [recode h]
    exact cascade _ _ _ _
  dsimp only [row]
  rw [launched,launched,launched,launched,
    Nat.add_comm (2^k*j) 1,compose 1,Nat.add_comm (2^k*j) 2,compose 2]
  exact ⟨h,c⟩

def code (f : Fin 16) (g : Fin 256) : Fin 4096 :=
  ⟨2^4*g.val+f.val,by omega⟩

theorem first (f : Fin 16) (g : Fin 256) (a b : Bool) :
    read (code f g).val a b=f.val.testBit (number a b) := by
  have l : number a b<4 := (show ∀a b,number a b<4 by decide) _ _
  rw [read,code,Nat.testBit_two_pow_mul_add _ (show f.val<2^4 from f.isLt),if_pos l]

theorem second (f : Fin 16) (g : Fin 256) (a b y : Bool) :
    use (code f g).val a b y=g.val.testBit (number a b+4*y.toNat) := by
  rw [use,code,Nat.testBit_two_pow_mul_add _ (show f.val<2^4 from f.isLt),
    if_neg (by omega),show 4+number a b+4*y.toNat-4=number a b+4*y.toNat by omega]

/-- Both tables are freely selectable before A, B, Y or Z is supplied. -/
theorem compiler (f : Fin 16) (g : Fin 256) (a b : Bool) :
    ∃k≤29, ∀s : Tape, ∀j,
      let t := data (row (code f g).val a b s)
      let u := 2^k*j
      let c := (!a)
      let d := b ^^ a
      (t u 0,t u 1)=(a,b) ∧
      (t (u+1) 0,t (u+1) 1)=(c,d) ∧
      t (u+1) 29=(t u 29 ^^ f.val.testBit (number a b)) ∧ t (u+1) 30=t u 30 ∧
      t (u+2) 29=t (u+1) 29 ∧
      t (u+2) 30=(t (u+1) 30 ^^ g.val.testBit (number c d+4*(t (u+1) 29).toNat)) := by
  obtain ⟨k,l,e⟩ := revisit (code f g) a b
  refine ⟨k,l,fun s j => ?_⟩
  obtain ⟨h,p⟩ := e s j
  let t := data (row (code f g).val a b s)
  let u := 2^k*j
  have q : t u 0=a := (h 0 (by decide)).trans (atZero _ 0)
  have r : t u 1=b := (h 1 (by decide)).trans (atZero _ 1)
  change PairLaw _ (t u) (t (u+1)) (t (u+2)) at p
  obtain ⟨v,x,y,_,z,w⟩ := p
  rw [q,r] at v
  rw [first,q,r] at x
  rw [second,(Prod.mk.inj v).1,(Prod.mk.inj v).2] at w
  exact ⟨Prod.ext q r,v,x,y,z,w⟩

end Field.Pair.Prime.Epoch.Half.Memory.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
