import Rule30.TransitBracketFastSource

/-!
Explicit short brackets surviving any fixed startup transient.
The same tapes can be compared arbitrarily far down their suffixes.
-/
namespace Rule30.Transit.Bracket.Short
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (pilot)
open Pulse (Word)
open Stride (Common Repeat)
open List (replicate)

variable {p n x y B : Nat}

theorem scale (h : Common p n x y) (a b : Nat) :
    Common p n (a*x+b) (a*y+b) := by
  obtain ⟨c,u,v,rfl,rfl⟩ := h
  refine ⟨a*c+b,a*u,a*v,?_,?_⟩ <;>
    rw [Nat.mul_add,Nat.add_right_comm] <;>
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem factor {u v c a b : Nat} (g : 2^n ∣ B^n)
    (l : u=c+B^n*13*a) (r : v=c+B^n*13*b) : Common 26 n (32*u) (32*v) := by
  obtain ⟨d,e⟩ := g
  refine ⟨32*c,16*d*a,16*d*b,?_,?_⟩ <;>
    simp only [l,r,e,Nat.mul_add,show 32=2*16 by decide,show 26=2*13 by decide,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem far {f : Bracket.Plan Word} {d : Int} {b : Bool}
    (h : Repeat f.seed p d)
    (u : ∀ n, Common p n (f.age (word true b (n+1))) (f.age (word true b (n+1+2)))) (i : Int) :
    ∃ K : Nat, ∀ n≥K, ∀ j≥i, f.row (word true b n) j=f.row (word true b (n+2)) j := by
  let k := (d-i).toNat
  refine ⟨k+1,?_⟩
  intro n l j g
  rw [f.prepared,f.prepared]
  have v := u (n-1)
  rw [show n-1+1=n by omega] at v
  exact (h.walk k).same (v.congruent (show k≤n-1 by omega)) j (by unfold k;omega)

theorem aligned {f : Bracket.Plan Word} {d : Int} {b : Bool}
    (h : Repeat f.seed p d)
    (u : ∀ n, Common p n (f.age (word true b (n+1))) (f.age (word true b (n+1+2)))) (i : Int) :
    ∃ n, n%3=0 ∧ ∀ j≥i, f.row (word true b n) j=f.row (word true b (n+2)) j := by
  obtain ⟨K,g⟩ := far h u i
  exact ⟨K*3, by omega, g _ (by omega)⟩

theorem queueMatch (p : Target) (n : Nat) :
    let f := (Binary.setup p.prog).marked p
    Common 2 n (f.age (word true false (n+1))) (f.age (word true false (n+1+2))) := by
  let w := word true false (n+1)
  have g : word true false (n+1+2)=w++[false,false] := by
    simp [word,w,List.replicate_add]
  have h : 2*2^n ∣ 2^(3*w.length) := by
    rw [Nat.mul_comm,←Nat.pow_succ]
    apply Nat.pow_dvd_pow
    simp [w,word];omega
  obtain ⟨a,l⟩ := h
  have e : Queue.stamp p.prog (w++[false,false])=Queue.stamp p.prog w+
      2*2^n*((Queue.panel p.prog).P*a*Queue.body [false,false]) := by
    simp only [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,Queue.append,l]
    rw [Nat.add_right_comm (Queue.body w),Nat.mul_add,Nat.add_right_comm _ _ 1]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [g]
  exact ⟨Queue.stamp p.prog w,0,_,by simp [w,Plan.marked,Binary.setup],e⟩

theorem hexMatch (n : Nat) :
    Common 26 n (Hex.board.age (word true false (n+1)))
      (Hex.board.age (word true false (n+1+2))) := by
  obtain ⟨c,h⟩ := Stride.Hex.aligned n
  obtain ⟨a,l⟩ := h []
  obtain ⟨b,r⟩ := h [false,false]
  rw [List.append_nil] at l
  have d := factor (show 2^n ∣ 16^n by
    rw [show 16=2^4 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)) l r
  have f (k : Nat) : Hex.board.age (word true false (k+1))=
      256*(32*Ring.body (Stride.zeros k))+6625 := by
    change 32*(Ring.body (true::false::Stride.zeros k)+1)+1=_
    rw [Ring.body,Ring.body.eq_2 false _,Stride.zeros_eq]
    simp only [List.head?_cons,show Ring.digit true (some false)=14 from rfl,
      show Ring.digit false (some false)=12 from rfl]
    omega
  have v : Stride.zeros n++[false,false]=Stride.zeros (n+2) := by
    rw [Stride.zeros,Stride.zeros,show n+2+1=n+1+2 by omega,List.replicate_add]
    rfl
  rw [v] at d
  rw [show n+1+2=n+2+1 by omega,f,f]
  exact scale d _ _

theorem bellMatch (p : Target) (z n : Nat) :
    let f := Chime.setup p z
    Common 26 n (f.age (word true true (n+1))) (f.age (word true true (n+1+2))) := by
  obtain ⟨c,h⟩ := Stride.Chime.aligned p n 2
  obtain ⟨a,l⟩ := h p (fun _ => rfl) z []
  obtain ⟨b,r⟩ := h p (fun _ => rfl) z [false,false]
  rw [List.append_nil] at l
  have d := factor (show 2^n ∣ 64^n by
    rw [show 64=2^6 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)) l r
  let c₀ := Bell.digit p 0 true (some true)
  let c₁ := Bell.digit p 1 true (some false)
  have g (k : Nat) : (Chime.setup p z).age (word true true (k+1))=
      4096*(32*Bell.body p z 2 (Stride.zeros k))+(32*(c₀+64*c₁+1)+1) := by
    change 32*(Bell.body p z 0 (true::true::Stride.zeros k)+1)+1=_
    rw [Bell.body,Bell.body.eq_2 p z (0+1) true _,Stride.zeros_eq]
    rw [List.head?_cons,List.head?_cons,show 0+1+1=2 from rfl,show 0+1=1 from rfl]
    unfold c₀ c₁
    omega
  have v : Stride.zeros n++[false,false]=Stride.zeros (n+2) := by
    rw [Stride.zeros,Stride.zeros,show n+2+1=n+1+2 by omega,List.replicate_add]
    rfl
  rw [v] at d
  dsimp only
  rw [show n+1+2=n+2+1 by omega,g,g]
  exact scale d _ _

end Rule30.Transit.Bracket.Short