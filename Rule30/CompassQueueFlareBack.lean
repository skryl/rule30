import Rule30.CompassQueueFlareLoad
import Rule30.QuickLibrarySteerBack

/-! In any predecessor of a Flare wall, the low half is the same
wall one time phase earlier, except for at most 32 cells by the
boundary. The right exterior can be kept blank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Back
open Center.Reverse (word)
open Quick.Seven.Library.Steer.Back (repair restore)

variable {x y : Row} {a p : Int} {t : Nat}

/-- The word 010 forces the cell immediately left of it
in the preceding row, regardless of the unknown right part. -/
private theorem force (x : Row) (j : Int)
    (a : Rule30.step x (j+1)=false) (b : Rule30.step x (j+2)=true)
    (c : Rule30.step x (j+3)=false) : x j=true := by
  rw [Rule30.step,show j+1-1=j by omega,show j+1+1=j+2 by omega] at a
  rw [Rule30.step,show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at b
  rw [Rule30.step,show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at c
  exact (show ∀ p q r s t, localRule p q r=false → localRule q r s=true →
    localRule r s t=false → p=true by decide) _ _ _ _ _ a b c

private theorem left (g : ∀ i≤a, Rule30.step x i=Rule30.step y i)
    (h : x a=true) (f : y a=true) (i : Int) (hi : i≤a) : x i=y i := by
  have hit (k : Nat) : x (a-↑k)=y (a-↑k) ∧ x (a-↑k-1)=y (a-↑k-1) := by
    induction k with
    | zero =>
      have e := g a (by omega)
      simp only [Rule30.step,localRule,h,f,Bool.true_or] at e
      simp only [Int.natCast_zero,Int.sub_zero,h,f,true_and]
      exact (show ∀ x y : Bool, (x ^^ true)=(y ^^ true) → x=y by decide) _ _ e
    | succ k ih =>
      rw [show a-↑(k+1:Nat)=a-↑k-1 by omega]
      refine ⟨ih.2,?_⟩
      have e := g (a-↑k-1) (by omega)
      rw [Rule30.step,Rule30.step,ih.2,show a-↑k-1+1=a-↑k by omega,ih.1] at e
      exact (show ∀ x y p q : Bool, localRule x p q=localRule y p q → x=y by decide) _ _ _ _ e
  have v := (hit (a-i).toNat).1
  rwa [show a-↑(a-i).toNat=i by omega] at v

/-- Five bits per phase, pointing to the next 010. -/
private def anchor (i : Nat) :=
  ((0x296c6b80110c800886400443214c74254008864004400886400443214c74254b00443214c740022190a600443214c74254b635cf8465300443214c74254b635cf84653a56d7c675be74010044008864298e84a80110c8531d09:Nat) >>> (5*i))%32

private theorem anchors : ∀ i : Fin 143,
    let d := anchor i.val
    d≤29 ∧ bit (↑i.val+↑d+1)=false ∧ bit (↑i.val+↑d+2)=true ∧
    bit (↑i.val+↑d+3)=false := by decide +kernel

theorem prior (g : Base (Rule30.step x) a p) : Base x (a-32) (p-71) := by
  intro i hi
  let r := (p+(i-a))%143
  let s : Fin 143 := ⟨r.toNat,by unfold r;omega⟩
  let d := anchor s.val
  let j := i+↑d
  let y : Row := fun k => bit (p+(k-a)-39)
  have v : (s.val:Int)=r := by dsimp [s,r];omega
  have h : d≤29 ∧ bit (↑s.val+↑d+1)=false ∧ bit (↑s.val+↑d+2)=true ∧
      bit (↑s.val+↑d+3)=false := anchors s
  obtain ⟨l,b,c,e⟩ := h
  have w (u : Int) : bit (↑s.val+↑d+u)=bit (p+(j+u-a)) := same (by unfold j r at *;omega)
  rw [w] at b c e
  have u (k : Int) : Rule30.step y k=bit (p+(k-a)) := by
    rw [Rule30.step]
    dsimp only [y]
    rw [show p+(k-1-a)-39=p+(k-a)-39-1 by omega,
      show p+(k+1-a)-39=p+(k-a)-39+1 by omega,tick]
    congr 1
    omega
  have z : j+3<a := by unfold j;omega
  have sameLeft (k : Int) (b : k≤j) : Rule30.step x k=Rule30.step y k := by
    rw [g _ (by omega),u]
  have f : x j=true := by apply force <;> rw [g _ (by omega)] <;> assumption
  have m : y j=true := by apply force <;> rw [u] <;> assumption
  rw [left sameLeft f m i (by unfold j;omega)]
  dsimp only [y]
  congr 1
  omega

theorem past (h : Base (run x t) a p) : Base x (a-32*↑t) (p-71*↑t) := by
  induction t generalizing a p with
  | zero => simpa using h
  | succ t ih =>
    rw [show a-32*↑(t+1:Nat)=a-32-32*↑t by omega,
      show p-71*↑(t+1:Nat)=p-71-71*↑t by omega]
    exact ih (prior h)

def blank : Row := fun _ => false

private theorem still (t : Nat) : run blank t=blank := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

def prepare (x : Row) (r : Int) (t : Nat) := repair blank t r x

theorem earlier {r : Int} (h : ∀ i≥r, x i=false) (t : Nat) :
    run (prepare x r t) t=x ∧ ∀ i>r-↑t, prepare x r t i=false := by
  have z := restore (x:=blank) (y:=x) (r:=r) (t:=t) (by
    intro i hi;rw [still,h i (by omega)];rfl)
  refine ⟨z.1,fun i hi => ?_⟩
  exact z.2 0 (by omega) i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Back
