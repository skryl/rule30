import Rule30.TransitBracketSource

/-!
A fixed clock cannot distinguish ages whose shifts are multiples
of its modulus. Positions 6i+3 and 6i+7 have phases zero and one,
are both odd, and admit a common expression for their weights on
all three layouts.
-/
namespace Rule30.Transit.Bracket.Pilot
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (pilot)
open Pulse (Word)
open List (replicate)
open Queue.Filter (Mark)
open Stride (Repeat)

def eligible (i : Nat) := i%2=1 ∧ i%3≠2

def Switch (f : Bracket.Plan Word) (B C : Nat) :=
  ∀ u v : Word, eligible u.length →
    f.age (u++true::v)=f.age (u++false::v)+C*B^(u.length-1)

def Tail (f : Bracket.Plan Word) := ∀ i : Int, ∃ K r : Nat,
  (∀ x y, f.age x%r=f.age y%r → ∀ j≥i, f.row x j=f.row y j) ∧
  ∀ n≥K, f.age (replicate n false)%r=f.age (replicate (n+2) false)%r

theorem tail {f : Bracket.Plan Word} {p : Nat} {d : Int}
    (h : Repeat f.seed p d)
    (u : ∀ n, Stride.Common p n (f.age (Stride.zeros n++[false,false]))
                              (f.age (Stride.zeros n))) : Tail f := by
  intro i
  let k := (d-i).toNat
  refine ⟨k+1,p*2^k,?_,?_⟩
  · intro x y e j l
    rw [f.prepared,f.prepared]
    exact (h.walk k).same e j (by unfold k;omega)
  intro n l
  have v := (u (n-1)).symm.congruent (show k≤n-1 by omega)
  rw [Stride.zeros,show n-1+1=n by omega] at v
  rw [List.replicate_add]
  exact v

theorem endBit (u : Word) (h : 0<u.length) : ∃ v a, u=v++[a] := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    cases u with
    | nil => exact ⟨[],b,rfl⟩
    | cons c u =>
      obtain ⟨v,a,e⟩ := ih (by simp)
      exact ⟨b::v,a,by rw [e,List.cons_append]⟩

variable {f : Bracket.Plan Word} {B C : Nat}

theorem Switch.weight (e : Switch f B C) {i j n : Nat} (l : i<j) (r : j<n)
    (a : eligible i) (b : eligible j) :
    f.age (pair i j n)=f.age (replicate n false)+C*B^(i-1)+C*B^(j-1) := by
  let u := replicate i false++true::replicate (j-i-1) false
  have len : u.length=j := by simp only [u,List.length_append,
    List.length_replicate,List.length_cons];omega
  have h := e u (replicate (n-j-1) false) (by rwa [len])
  rw [len] at h
  have g := e (replicate i false) (replicate (n-i-1) false) (by rwa [List.length_replicate])
  rw [List.length_replicate,←List.replicate_succ (a:=false),
    ←List.replicate_add,show i+(n-i-1+1)=n by omega] at g
  have z : u++false::replicate (n-j-1) false=
      replicate i false++true::replicate (n-i-1) false := by
    rw [show u=_ from rfl]
    unfold u
    rw [List.append_assoc,List.cons_append,←List.replicate_succ (a:=false),
      ←List.replicate_add,show j-i-1+(n-j-1+1)=n-i-1 by omega]
  rw [z,g] at h
  simpa only [pair,u,List.append_assoc,List.cons_append] using h

theorem later {i j : Nat} (h : Tail f) (e : Switch f B C) (d : Int)
    (l : i<j) (a : eligible i) (b : eligible j) :
    ∃ n : Nat, j<n ∧ n%3=0 ∧ ∀ k≥d, f.row (pair i j n) k=f.row (pair i j (n+2)) k := by
  obtain ⟨K,r,v,g⟩ := h d
  let n := 3*(K+j+1)
  have u : j<n := by unfold n;omega
  have t : K≤n := by unfold n;omega
  refine ⟨n,u,by unfold n;omega,v _ _ ?_⟩
  rw [e.weight l u a b,e.weight l (show j<n+2 by omega) a b]
  exact align (align (g n t) _) _

def replace (f : Bracket.Plan Word) := f.marked pilot

theorem positions (h : Tail f) (e : Switch f B C) {i d : Nat}
    (a : i%6=3) (b : d%6=0) (c : 4<d) (v : 0<B) :
    let u := C*(B^(i+d-1)-B^(i-1))
    (replace f).late u (u*B^4) := by
  intro u t
  have a₁ : eligible i := by unfold eligible;omega
  have a₂ : eligible (i+4) := by unfold eligible;omega
  have a₃ : eligible (i+d) := by unfold eligible;omega
  have a₄ : eligible (i+d+4) := by unfold eligible;omega
  obtain ⟨K,r,p,g⟩ := h t
  let n := 3*(K+i+d+5)
  have l : i+d+4<n := by unfold n;omega
  have z : n%3=0 := by unfold n;omega
  refine ⟨pair i (i+4) n,pair (i+4) (i+d) n,pair (i+d) (i+d+4) n,
    pair (i+4) (i+d) (n+2),silent (by omega) (by omega) (by omega) (by omega) z,
    hit (by omega) (by omega) (by omega) (by omega) z,
    silent (by omega) l (by omega) (by omega) z,
    longer (by omega) (by omega) (by omega) (by omega) z,?_,?_,?_⟩
  · change f.age _+u=f.age _
    rw [e.weight (by omega) (by omega) a₁ a₂,e.weight (by omega) (by omega) a₂ a₃]
    have x := Nat.mul_le_mul_left C (Nat.pow_le_pow_right v (show i-1≤i+d-1 by omega))
    unfold u;rw [Nat.mul_sub];omega
  · change f.age _+u*B^4=f.age _
    rw [e.weight (by omega) (by omega) a₂ a₃,e.weight (by omega) l a₃ a₄,
      show i+4-1=i-1+4 by omega,show i+d+4-1=i+d-1+4 by omega,
      Nat.pow_add,Nat.pow_add]
    have x := Nat.mul_le_mul_left C (Nat.pow_le_pow_right v (show i-1≤i+d-1 by omega))
    unfold u
    rw [Nat.mul_sub,Nat.sub_mul,←Nat.mul_assoc C,←Nat.mul_assoc C]
    have := Nat.mul_le_mul_right (B^4) x
    omega
  apply p
  rw [e.weight (by omega) (by omega) a₂ a₃,e.weight (by omega) (by omega) a₂ a₃]
  exact align (align (g n (by unfold n;omega)) _) _

theorem anyClock (h : Tail f) (e : Switch f B C) (v : 1<B) (c : 0<C)
    {m : Nat} (pos : 0<m) :
    ∃ a b, 0<a ∧ 0<b ∧ a%m=0 ∧ b%m=0 ∧ (replace f).late a b := by
  obtain ⟨i,j,l,r,g⟩ := Cascade.duplicate m (fun n => B^(6*n+2)%m) (fun _ => Nat.mod_lt _ pos)
  let s := 6*i+3
  let d := 6*(j-i)
  have a : s%6=3 := by unfold s;omega
  have b : d%6=0 := by unfold d;omega
  have k : 4<d := by unfold d;omega
  let u := C*(B^(s+d-1)-B^(s-1))
  have strict : B^(s-1)<B^(s+d-1) := Nat.pow_lt_pow_right v (by omega)
  have pu : 0<u := Nat.mul_pos c (by omega)
  have q : u%m=0 := by
    have eq : B^(s+d-1)%m=B^(s-1)%m := by
      rw [show s+d-1=6*j+2 by unfold s d;omega,show s-1=6*i+2 by unfold s;omega]
      exact g.symm
    unfold u
    rw [Nat.mul_mod,Plan.diff eq (Nat.le_of_lt strict),Nat.mul_zero,Nat.zero_mod]
  exact ⟨u,u*B^4,pu,Nat.mul_pos pu (Nat.pow_pos (by omega)),
    q,by rw [Nat.mul_mod,q,Nat.zero_mul,Nat.zero_mod],positions h e a b k (by omega)⟩

end Rule30.Transit.Bracket.Pilot