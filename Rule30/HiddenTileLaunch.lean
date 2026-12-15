import Rule30.HiddenTileWire

/-!
The two installations differ only at rays d−2 and d−1. A common
single changed bit in the next six tiles releases a hidden tile label
into the two phases of the same moving front.
-/
namespace Rule30.HiddenTile
open Ruler (frame)

def trigger : Nat := 0x7294fd1ca53f47294fd1ca53f47294fd1ca5bf4
def head (b : Bool) := 2^26*trigger + tile b
def Loaded (x : Row) (d : Int) (b : Bool) : Prop :=
  Fresh x (d-26) 0 ∧ Strip x (d-26) 182 (head b)

def delay (b : Bool) : Nat := if b then 119 else 68
def distance (b : Bool) : Nat := if b then 130 else 78
def initial (b : Bool) : Nat :=
  let z := 2^26*head b + tile false
  let w := 2^26*z + tile false
  if b then 2^26*(2^26*w + tile false) + tile false else w

theorem extra {x : Row} {j : Int} {k p : Nat} (h : Fresh x j 0) (g : Strip x j k p) :
    Fresh x (j-26) 0 ∧ Strip x (j-26) (k+26) (2^26*p + tile false) := by
  refine ⟨left h (by decide) (by decide),?_⟩
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ (show tile false < 2^26 by decide)]
  split
  · rw [h _ (by omega),lane,show ((j-26+↑i-j)%26).toNat=i by omega]
    rfl
  · rw [show j-26+↑i=j+↑(i-26) by omega]
    exact g _ (by omega)

theorem Loaded.start {x : Row} {d : Int} {b : Bool} (h : Loaded x d b) :
    Fresh x (d-distance b) 0 ∧ Strip x (d-distance b) (distance b+156) (initial b) := by
  obtain ⟨f,g⟩ := extra h.1 h.2
  cases b with
  | false =>
    rw [show d-↑(distance false)=d-26-26-26 by unfold distance;simp;omega]
    exact extra f g
  | true =>
    rw [show d-↑(distance true)=d-26-26-26-26-26 by unfold distance;simp;omega]
    obtain ⟨a,c⟩ := extra f g
    obtain ⟨u,v⟩ := extra a c
    exact extra u v

def seedRun (b : Bool) : Nat → Nat
  | 0 => initial b
  | t+1 => tick (seedRun b t)

theorem guard : ∀ b, ∀ t : Fin (delay b),
    2≤distance b+156-2*t.val ∧ (seedRun b t.val)%4=clock false t.val%4 := by
  decide +kernel

theorem Loaded.strip {x : Row} {d : Int} {b : Bool} (h : Loaded x d b)
    (t : Nat) (ht : t≤delay b) :
    Fresh (frame x t) (d-distance b) t ∧
    Strip (frame x t) (d-distance b) (distance b+156-2*t) (seedRun b t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.start
  | succ t ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    obtain ⟨l,r⟩ := guard b ⟨t,ht⟩
    refine ⟨f.next g l r,?_⟩
    rw [show distance b+156-2*(t+1)=distance b+156-2*t-2 by omega]
    exact g.next

def startIndex (b : Bool) : Nat := if b then 8 else 10

theorem arrival : ∀ b, startIndex b < (stage 68).count ∧
    (stage 68).width (startIndex b) ≤ distance b+156-2*delay b ∧
    (seedRun b (delay b))%2^((stage 68).width (startIndex b))=(stage 68).value (startIndex b) := by
  decide +kernel

theorem Loaded.launched {x : Row} {d : Int} {b : Bool} (h : Loaded x d b) :
    Ready (frame x (delay b)) (d-distance b) := by
  obtain ⟨f,g⟩ := h.strip (delay b) (by omega)
  obtain ⟨a,l,r⟩ := arrival b
  refine ⟨?_, _,a,g.trim l r⟩
  cases b <;> exact f

/-- A physical bit sent through arbitrarily many intact tiles. Its ray
decreases by 78 per round, so its absolute site decreases by ten. -/
theorem Loaded.read {x : Row} {d : Int} {b : Bool} (h : Loaded x d b) (n : Nat) :
    run x (68*(n+1)) (d-10*↑(n+1)+5)=b := by
  cases b with
  | false =>
    have z := (h.launched.travel n).zero
    rw [←Ruler.add,frame] at z
    unfold delay distance at z
    simp only [Bool.false_eq_true, if_false] at z
    rw [show 68+68*n=68*(n+1) by omega,
      show d-↑(78:Nat)-78*↑n+5+↑(68*(n+1))=d-10*↑(n+1)+5 by omega] at z
    exact z
  | true =>
    cases n with
    | zero =>
      have w := (h.strip 68 (by decide)).2 57 (by decide)
      have z : (seedRun true 68).testBit 57=true := by decide +kernel
      rw [frame,z,show d-↑(distance true)+↑(57:Nat)+↑(68:Nat)=d-10*↑(0+1:Nat)+5 by
        change d-130+57+68=d-10*1+5;omega] at w
      exact w
    | succ n =>
      have z := (h.launched.travel n).one
      rw [←Ruler.add,←Ruler.add,frame] at z
      unfold delay distance at z
      simp only [if_true] at z
      rw [show 119+(68*n+17)=68*(n+1+1) by omega,
        show d-↑(130:Nat)-78*↑n-21+↑(68*(n+1+1))=d-10*↑(n+1+1)+5 by omega] at z
      exact z

end Rule30.HiddenTile
