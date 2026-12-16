import Rule30.CopperGuardChimeTrace
import Rule30.ForwardLoomEcho
import Rule30.Cascade
/-!
Long enough period-eleven agreement at a pair forces a spatial repeat
in the reconstructed strip. Compare only positions congruent modulo 143.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open ForwardLoom.Echo (reading western)
open Plan.Packed (pack pack_bit pack_lt)

def width : Nat := 15+143*2^22
def station (n : Nat) : Int := 15+143*↑n

def notes (x : Row) (s : Nat) (i : Int) (n : Nat) :=
  if n<11 then run x (s+n) i else run x (s+(n-11)) (i+1)

def Echo (x : Row) (s : Nat) (i j : Int) :=
  ∀ t<11, reading x i (s+t)=reading x j (s+t)

def Beat (x : Row) (s : Nat) (i : Int) := run x s i=run x (s+11) i

variable {x : Row} {s : Nat} {i j : Int}

theorem duplicate (x : Row) (s : Nat) :
    ∃ a b, a<b ∧ b≤2^22 ∧ Echo x s (station a) (station b) := by
  obtain ⟨a,b,l,r,e⟩ := Cascade.duplicate (2^22)
    (fun n => pack (notes x s (station n)) 22) (fun _ => pack_lt _ _)
  refine ⟨a,b,l,r,?_⟩
  have u (k : Nat) (h : k<22) : notes x s (station a) k=notes x s (station b) k := by
    have g := congrArg (fun f : Nat => f.testBit k) e
    simpa only [pack_bit,decide_eq_true h,Bool.true_and] using g
  intro t h
  apply Prod.ext
  · simpa only [notes,if_pos h] using u t (by omega)
  simpa only [notes,if_neg (show ¬t+11<11 by omega),Nat.add_sub_cancel]
    using u (t+11) (by omega)

theorem prior (a : Beat x s i) (b : Beat x s j) (e : Echo x s i j) :
    Echo x s (i-1) (j-1) := by
  intro t h
  have f := e t h
  simp only [reading,Prod.mk.injEq] at f
  have g : run x (s+t+1) i=run x (s+t+1) j := by
    rw [Nat.add_assoc]
    by_cases p : t+1<11
    · exact congrArg Prod.fst (e (t+1) p)
    rw [show t+1=11 by omega,←a,←b]
    exact congrArg Prod.fst (e 0 (by decide))
  simp only [run,step,f.1,f.2,localRule,Bool.xor_left_inj] at g
  rw [reading,reading,Int.sub_add_cancel,Int.sub_add_cancel,g,f.1]

theorem extend (e : Echo x s i j) (h : i<j) (k : Nat)
    (r : ∀ z, i-↑k≤z → z≤j → Beat x s z) : Echo x s (i-k) (j-k) := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    have v := prior (r (i-k) (by omega) (by omega))
      (r (j-k) (by omega) (by omega)) (ih (fun z p => r z (by omega)))
    rwa [show i-↑(k+1:Nat)=i-k-1 by omega,show j-↑(k+1:Nat)=j-k-1 by omega]

end Rule30.Copper.GuardChime
