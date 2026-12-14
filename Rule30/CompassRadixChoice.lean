import Rule30.CompassRadixProgram

/-!
At width two, compare two programs on the same input registers
X=x and D=0. One increments X. The other increments D. For every
even upper rank they differ by just binary rank bit one. Their
first scans agree and the peer readings are opposite.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (gray index Words)

theorem down {n : Nat} (a : n.testBit 0=false) : 0=index n := by
  by_cases p : 0<index n
  · have u := Sweep.small p;rw [a] at u;contradiction
  omega

theorem parity {h : Nat} (e : h.testBit 0=false) :
    sign 2 0 h=false ∧ sign 2 1 h=true ∧ sign 2 2 h=false := by
  have x := shift 2 (fun _ => true) h 0
  have y := shift 1 (fun _ => true) h 0
  have z := shift 0 (fun _ => true) h 0
  rw [e] at x y z
  have u := low 2 (fun _ => true) h (i:=1) (by decide)
  have v := low 2 (fun _ => true) h (i:=0) (by decide)
  have f := low 1 (fun _ => true) h (i:=0) (by decide)
  rw [Gray.bit,x] at u
  rw [Gray.bit] at v
  rw [Bool.xor_false] at u
  rw [u] at v
  rw [Gray.bit,y,Bool.xor_false] at f
  exact ⟨Bool.eq_false_iff.mpr (by change ¬(join 2 (fun _ => true) h).testBit 0=true;intro t;rw [t] at v;contradiction),f,z⟩

theorem shape {n h : Nat} (a : n >>> 3=h) (b : n.testBit 0=false)
    (c : n.testBit 2=true) : n=8*h+4+2*(n.testBit 1).toNat := by
  rw [Nat.shiftRight_eq_div_pow] at a
  change n/8=h at a
  rw [Nat.testBit_zero] at b
  rw [Nat.testBit_add_one,Nat.testBit_add_one,Nat.testBit_zero] at c
  rw [Nat.testBit_add_one,Nat.testBit_zero]
  rw [Nat.div_div_eq_div_mul] at c
  change decide (n/4%2=1)=true at c
  have u : n/4/2=n/8 := Nat.div_div_eq_div_mul _ _ _
  have v : n/2/2=n/4 := Nat.div_div_eq_div_mul _ _ _
  by_cases e : n/2%2=1 <;> simp [e] at b c ⊢ <;> omega

theorem inputs {h : Nat} (e : h.testBit 0=false) :
    block 2 0 0 h=8*h+4 ∧ block 2 1 0 h=8*h+6 := by
  obtain ⟨u,v,_⟩ := parity e
  have a : (block 2 0 0 h).testBit 0=false := by
    rw [block,ones,u,if_neg (by decide),edge (by decide) (by decide),u]
  have b : (block 2 0 0 h).testBit 1=false := by
    rw [block,ones,u,if_neg (by decide),edge (by decide) (by decide),u]
  have c : (block 2 0 0 h).testBit 2=true := by
    have g : (gray (block 2 0 0 h)).testBit 1=true := mask _ _ _ _ (by decide) (by decide)
    rw [Gray.bit,b,Bool.false_xor] at g;exact g
  have d : (block 2 1 0 h).testBit 0=false := by
    rw [block,ones,v,if_pos rfl,before (by decide) (by decide),v];rfl
  have f : (block 2 1 0 h).testBit 1=true := by
    rw [block,ones,v,if_pos rfl,edge (by decide) (by decide),v]
  have g : (block 2 1 0 h).testBit 2=true := by
    rw [block,ones,v,if_pos rfl,edge (by decide) (by decide),v]
  constructor
  · rw [shape (n:=block 2 0 0 h) (above (by decide) _ _) a c,b];simp
  rw [shape (n:=block 2 1 0 h) (above (by decide) _ _) d g,f];simp

def fork (m : Nat) (p : Program) (x : Nat) := rank 2 (m::p) ((m+1)*x)

theorem select {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) :
    fork 0 p x=8*rank 3 p x+4 ∧ fork 1 p x=8*rank 3 p x+6 := by
  have a (m : Nat) (u : m≤2) : fork m p x=block 2 m 0 (rank 3 p x) := by
    have b := splitDigit (w:=2) (by decide) (m::p) (Nat.zero_le _) x
    rw [top,Nat.min_eq_left u,Nat.add_zero] at b
    exact b
  rw [a _ (by decide),a _ (by decide)]
  exact inputs e

end Rule30.Rotor.Front.Pair.Compass.Radix
