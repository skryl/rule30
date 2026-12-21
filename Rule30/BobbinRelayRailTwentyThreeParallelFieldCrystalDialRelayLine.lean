import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayShield

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Iterated carry propagation with a local wiring theorem. The position
of each block depends only on its index. The carry is absent from the
stock after the first header. Arbitrary later tape survives the run.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.Trio.Logic

abbrev Items := List (Bool × Bool)

def schedule (step : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => step j + schedule step (next j) m

def elapsed := schedule duration
def lengthAt := schedule span

def age (j : Nat) : Nat → Nat
  | 0 => j
  | m+1 => age (next j) m

def stock (j : Nat) : Items → Tape → Tape
  | [],s => s
  | (a,b)::u,s => full j a b (stock (next j) u s)

def delivered (c : Bool) : Items → Bool
  | [] => c
  | (a,b)::u => delivered (carryBit a b c) u

theorem date (j m : Nat) : 12*j+elapsed j m=12*age j m := by
  unfold elapsed
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [schedule,age,←Nat.add_assoc,advance,ih]

theorem join (u v : Items) (j : Nat) (s : Tape) :
    stock j (u++v) s=stock j u (stock (age j u.length) v s) := by
  induction u generalizing j with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    rw [List.cons_append,stock,stock,List.length_cons,age,ih]

variable {c₁ : Bool} {items : Items}

theorem reach (h : Mark x n (register c₁)) (d : drop x n=stock j items s) :
    let y := steps x (elapsed j items.length)
    let r := n+lengthAt j items.length
    Mark y r (register (delivered c₁ items)) ∧ drop y r=s := by
  dsimp only [elapsed,lengthAt]
  induction items generalizing x n j c₁ with
  | nil => exact ⟨h,d⟩
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    rw [stock] at d
    obtain ⟨_,_,v,e⟩ := stage h d
    rw [List.length_cons,schedule,schedule,steps_add,←Nat.add_assoc,delivered]
    exact ih v e

theorem digit (p q : Items) (a b : Bool) (h : Mark x n (register c₁))
    (d : drop x n=stock j (p++(a,b)::q) s) :
    let t := elapsed j p.length+10
    let r := n+lengthAt j p.length
    steps x t (r+6)=sum a b (delivered c₁ p) ∧
    steps x t (r+8)=carryBit a b (delivered c₁ p) := by
  rw [join] at d
  obtain ⟨u,e⟩ := reach h d
  rw [stock] at e
  obtain ⟨f,g,_,_⟩ := stage u e
  dsimp only
  rw [steps_add]
  exact ⟨f,g⟩

theorem block (p q : Items) (a b : Bool) (j : Nat) (s : Tape) :
    drop (reserve j (stock j (p++(a,b)::q) s)) (lengthAt j p.length)=
    reserve (age j p.length) (full (age j p.length) a b
      (stock (next (age j p.length)) q s)) := by
  induction p generalizing j with
  | nil => exact Hidden.zero _
  | cons w p ih =>
    obtain ⟨c,d⟩ := w
    obtain ⟨f,g,r⟩ := separate j c d
    rw [List.cons_append,stock,r,List.length_cons,age,lengthAt,schedule,Rec.split,g.endAt]
    exact ih _

theorem isolated (p q p' q' : Items) (a b : Bool) (j : Nat) (s t : Tape)
    (e : p.length=p'.length) (l : i<span (age j p.length)) :
    reserve j (stock j (p++(a,b)::q) s) (lengthAt j p.length+i)=
      reserve j (stock j (p'++(a,b)::q') t) (lengthAt j p.length+i) := by
  have h := block p' q' a b j t
  rw [←e] at h
  have v := block p q a b j s
  obtain ⟨f,g,r⟩ := separate (age j p.length) a b
  rw [r] at h v
  exact (congrFun v i).trans ((g.same _ _ i l).trans (congrFun h i).symm)

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
