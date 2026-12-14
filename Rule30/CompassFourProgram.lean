import Rule30.CompassFour

/-!
There is one arbitrary toggle function per data bit. The updated
bit depends on its own input and on any inputs strictly to its
right. In the order d, b, a, c the functions have 1, 2, 4 and 8
entries. Fifteen program bits suffice, with no unused keys.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open Plan.Packed (pack pack_lt pack_bit)
open Ruler

structure Program where
  d : Bool
  b : Bool → Bool
  a : Bool → Bool → Bool
  c : Bool → Bool → Bool → Bool

def Program.apply (o : Program) (s : State) : State :=
  ⟨s.d ^^ o.d,s.b ^^ o.b s.d,s.a ^^ o.a s.d s.b,s.c ^^ o.c s.d s.b s.a⟩

def Program.undo (o : Program) (s : State) : State :=
  let d := s.d ^^ o.d
  let b := s.b ^^ o.b d
  let a := s.a ^^ o.a d b
  ⟨d,b,a,s.c ^^ o.c d b a⟩

theorem Program.invert (o : Program) (s : State) :
    o.undo (o.apply s)=s ∧ o.apply (o.undo s)=s := by
  simp [apply,undo,Bool.xor_assoc]

def Program.entry (o : Program) : Nat → Bool
  | 0 => o.b false
  | 1 => o.a false false
  | 2 => o.a false true
  | 3 => o.c false false false
  | 4 => o.c false true false
  | 5 => o.c false false true
  | 6 => o.c false true true
  | 7 => o.b true
  | 8 => o.a true false
  | 9 => o.a true true
  | 10 => o.c true false false
  | 11 => o.c true true false
  | 12 => o.c true false true
  | 13 => o.c true true true
  | 14 => o.d
  | _ => false

def Program.compile (o : Program) : Key := ⟨pack o.entry 15,pack_lt _ _⟩

theorem Program.correct (o : Program) : act o.compile=o.apply := by
  funext s
  cases s with
  | mk d b a c =>
    simp only [act,apply,compile,pack_bit]
    cases d <;> cases b <;> cases a <;> simp [slot,entry,Bool.toNat]

def recover (f : State → State) : Program where
  d := (f ⟨false,false,false,false⟩).d
  b := fun d => (f ⟨d,false,false,false⟩).b
  a := fun d b => (f ⟨d,b,false,false⟩).a
  c := fun d b a => (f ⟨d,b,a,false⟩).c

theorem recover.apply (o : Program) : recover o.apply=o := by
  simp [recover,Program.apply]

theorem recover.key (k : Key) : (recover (act k)).compile=k := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Program.compile]
  simp only [pack_bit]
  by_cases lo : i<15
  · rw [decide_eq_true lo,Bool.true_and]
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
        i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Program.entry,recover,act,slot,Bool.toNat]
  have z : k.val<2^15 := k.isLt
  rw [decide_eq_false lo,Bool.false_and,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem distinct {i j : Key} (e : act i=act j) : i=j :=
  (recover.key i).symm.trans ((congrArg (fun f => (recover f).compile) e).trans (recover.key j))

theorem Program.execute (o : Program) (s : State) (n : Nat) :
    let y := frame (seed o.compile s) (512*n)
    Ready y o.compile (read y) ∧
      read (frame (seed o.compile s) (512*(n+1)))=o.apply (read y) := by
  dsimp only
  have h := (seed.ready o.compile s).forever n
  rw [h.bits,Nat.mul_succ,add,h.next.bits,o.correct]
  exact ⟨h,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Four
