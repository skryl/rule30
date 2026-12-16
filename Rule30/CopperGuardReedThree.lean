import Rule30.CopperGuardReedRun

/-! Three independent flag inputs. The bits at offsets 7, 12, 20
are delivered at offset 7 at ticks 0, 11, 22, until the first high.
No conditions on sites at or beyond offset 30. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Packet (Has evolve)

def code (a b c : Bool) := 0x108+128*a.toNat+4096*b.toNat+1048576*c.toNat
def pack (a b c : Bool) := 0x2d2107+4194304*code a b c
def value (a b c : Bool) (j : Nat) := if j=0 then a else if j=1 then b else c
def visible (a b c : Bool) (j : Nat) :=
  (evolve (pack a b c) (11*j) >>> (22-11*j))%256

def Loaded (x : Row) (d : Int) (a b c : Bool) :=
  Base x d 119 ∧ Has x d 30 (code a b c)

variable {x : Row} {d : Int} {a b c : Bool} {k : Nat}

theorem cone (g : Loaded x d a b c) : Has x (d-22) 52 (pack a b c) := by
  have q : ∀a b c : Bool,∀i : Fin 52,(pack a b c).testBit i.val=
      if i.val<22 then bit (97+↑i.val) else (code a b c).testBit (i.val-22) := by
    decide +kernel
  intro i v
  rw [q a b c ⟨i,v⟩]
  dsimp only
  split
  · rw [g.1 _ (by omega),show 119+(d-22+↑i-d)=97+↑i by omega]
  rw [g.2 _ (by omega),show d+↑(i-22:Nat)=d-22+↑i by omega]

theorem trace (g : Loaded x d a b c) (l : k<3) :
    word (run x (11*k)) d 8=visible a b c k := by
  have z := (cone g).after (11*k) (m:=52-2*(11*k)) (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  unfold visible
  rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow]
  by_cases u : i<8
  · rw [decide_eq_true u,Bool.true_and,word_bit _ _ u,Nat.testBit_shiftRight,
      z _ (by omega)]
    congr 1;omega
  rw [decide_eq_false u,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem table : ∀a b c : Bool,∀i : Fin 3,
    (i.val=0 ∨ a=false) → (i.val≤1 ∨ b=false) →
      visible a b c i.val=8+128*(value a b c i.val).toNat := by decide +kernel

theorem delivery (g : Loaded x d a b c) (l : k<3)
    (v : ∀j<k,value a b c j=false) :
    word (run x (11*k)) d 8=8+128*(value a b c k).toNat := by
  rw [trace g l]
  apply table a b c ⟨k,l⟩
  · by_cases e : k=0
    · exact .inl e
    exact .inr (v 0 (by omega))
  by_cases e : k≤1
  · exact .inl e
  exact .inr (v 1 (by omega))

theorem route (g : Loaded x d a b c) (l : k<3)
    (v : ∀j<k,value a b c j=false) :
    test x d k ↔ value a b c k=true := by
  have y := delivery g l v
  have f := Port.shrink (run x (11*k)) d 8 4 (by decide)
  rw [y] at f
  unfold test fires
  rw [packed] at y
  cases h : value a b c k <;> rw [h] at y f <;> simp at y f ⊢ <;> omega

theorem ready (g : Loaded x d a b c) : Rest x d := by
  have y := delivery (k:=0) g (by decide) (fun _ l => by omega)
  change word x d 8=8+128*a.toNat at y
  have q := Port.shrink x d 8 4 (by decide)
  rw [y] at q
  refine ⟨g.1,?_⟩
  cases a <;> exact q.symm

theorem winner {n : Nat} (g : Loaded x (start n) a b c) (l : k<3)
    (v : ∀j<k,value a b c j=false) (e : value a b c k=true) :
    first x (11*k+(16+26*n)) := by
  refine report (ready g) ⟨(route g l v).mpr e,?_⟩
  intro j u f
  have q := (route g (show j<3 by omega) (fun i r => v i (by omega))).mp f
  rw [v j u] at q
  contradiction

end Rule30.Copper.GuardReed
