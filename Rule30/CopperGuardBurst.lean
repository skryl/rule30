import Rule30.CopperGuardForward

/-!
After the first marked write, the flag reaches the packet head
and returns in arbitrarily long runs. Packet ordinals here include
the initial launch, numbered zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Siren (Tape plain train more write after add First earliest)

variable (p : Target) (w : Word)

theorem packets (m : Nat) : ∃ j u, after (start p w) (4*m)=packet p j u := by
  induction m with
  | zero => exact ⟨0,plain w,source p w⟩
  | succ m ih =>
    obtain ⟨j,u,h⟩ := ih
    rw [Nat.mul_succ,add,h]
    cases u with
    | nil => exact ⟨j,[],Seal.frozen ..⟩
    | cons a u => exact ⟨_,_,cycle p j u a⟩

theorem pass (u v : Tape) (j : Nat) :
    ∃ z, after (packet p j (u++v)) (4*u.length)=packet p (j+u.length) (v++z) := by
  induction u generalizing j v with
  | nil => exact ⟨[],by simp [after,iterateSource]⟩
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,show 4*(u.length+1)=4+4*u.length by omega,
      add _ 4,cycle,List.append_assoc,show j+(u.length+1)=j+1+u.length by omega]
    obtain ⟨z,e⟩ := ih (v++write p j a) (j+1)
    exact ⟨write p j a++z,by rw [e,List.append_assoc]⟩

theorem expand (n : Nat) (u : Tape) (j : Nat) :
    after (packet p j (train n++u)) (4*n)=packet p (j+n) (u++train (2*n)) := by
  induction n generalizing j u with
  | zero => simp [train,after,iterateSource]
  | succ n ih =>
    rw [more,List.cons_append,show 4*(n+1)=4+4*n by omega,add _ 4,cycle,write,
      List.append_assoc,ih,show j+1+n=j+(n+1) by omega,List.append_assoc,
      show 2*(n+1)=2*n+1+1 by omega,more,more]
    rfl

def Front (m n : Nat) :=
  ∃ v, after (start p w) (4*m)=packet p m (train n++v)

theorem renew (m n : Nat) (h : Front p w m n) :
    ∃ l≥m+n, Front p w l (2*n) := by
  obtain ⟨v,f⟩ := h
  obtain ⟨z,g⟩ := pass p v (train (2*n)) (m+n)
  refine ⟨m+n+v.length,by omega,z,?_⟩
  rw [Nat.mul_add,Nat.mul_add,add _ (4*m+4*n),add _ (4*m),f,expand,g]

theorem written (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, after (start p w) (4*(i+1))=packet p (i+1) (plain v++[none]) := by
  rw [Seal.begin] at h
  obtain ⟨v,e,f⟩ := reaches p 0 w i h
  rw [Nat.zero_add] at e f
  have m := h.1
  rw [e] at m
  rw [source,Nat.mul_succ,add,f,cycle,write,Siren.signal m]
  exact ⟨v,rfl⟩

theorem growth (h : Halts next p.marked (initial p.prog w)) (n : Nat) :
    ∃ m≥n, Front p w m (2^n) := by
  induction n with
  | zero =>
    obtain ⟨i,f⟩ := (earliest ..).mp h
    obtain ⟨v,e⟩ := written p w i f
    obtain ⟨z,g⟩ := pass p (plain v) [none] (i+1)
    refine ⟨i+1+(plain v).length,Nat.zero_le _,z,?_⟩
    rw [Nat.mul_add,add,e,g];rfl
  | succ n ih =>
    obtain ⟨m,a,g⟩ := ih
    obtain ⟨s,b,f⟩ := renew p w m _ g
    have := Nat.two_pow_pos n
    rw [Nat.pow_succ,Nat.mul_comm (2^n)]
    exact ⟨s,by omega,f⟩

theorem combine (k n : Nat) : train (n+k)=train n++train k := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,more,more,ih,List.cons_append]

theorem unlimited (h : Halts next p.marked (initial p.prog w)) (n b : Nat) :
    ∃ m≥b, Front p w m (n+1) := by
  obtain ⟨m,f,v,g⟩ := growth p w h (n+b)
  have e : n+b<2^(n+b) := Nat.lt_two_pow_self
  let k := 2^(n+b)-(n+1)
  rw [show 2^(n+b)=n+1+k by unfold k;omega,combine,List.append_assoc] at g
  exact ⟨m,by omega,train k++v,g⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
