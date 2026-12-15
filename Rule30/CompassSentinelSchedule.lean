import Rule30.CompassSentinelObserver

/-!
The recognized rows continue through arbitrarily many
instructions, including after the original tape empties. The
next row after any one is later than it and uniquely forced.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Seal (state check date)

variable (p : Target) (w : Word)

theorem stages (h : Endless p (initial p.prog w)) (n : Nat) :
    ∃ u v, u.length=n ∧ check p 0 w u v=true ∧ v≠[] ∧
      iterateSource next (initial p.prog w) n=state p n v := by
  rw [Seal.begin] at h ⊢
  obtain ⟨u,v,a,b,g⟩ := Seal.prior (h n)
  rw [Nat.zero_add] at g
  exact ⟨u,v,a,b,fun f => h n (by rw [g];exact f),g⟩

theorem later (h : Endless p (initial p.prog w)) (n : Nat) :
    ∃ u v, u.length=n ∧ check p 0 w u v=true ∧ n<date p w u v := by
  induction n with
  | zero => exact ⟨[],w,rfl,Seal.empty.mpr rfl,by rw [Seal.opening];decide⟩
  | succ n ih =>
    obtain ⟨x,y,r,g,a⟩ := ih
    obtain ⟨u,v,s,k,_,_⟩ := stages p w h (n+1)
    have := Seal.lt g k (by omega)
    exact ⟨u,v,s,k,by omega⟩

theorem cofinal (n : Nat) : ∃ t>n, Seal.Entry (run (input p w) t) := by
  obtain ⟨u,v,_,a,b⟩ := later _ _ (endless p w) n
  exact ⟨_,b,(Seal.when ..).mpr ⟨u,v,a,rfl⟩⟩

theorem exactStep (h : Endless p (initial p.prog w)) (n : Nat) :
    ∃ u v, u.length=n ∧ v≠[] ∧
      compare p (Bell.phase p 0) w u v=true ∧
      Seal.Entry (run (Bell.input p w) (date p w u v)) ∧
      (Alarm (run (Bell.input p w) (date p w u v)) ↔
        p.marked (iterateSource next (initial p.prog w) n)) := by
  obtain ⟨u,v,a,b,f,g⟩ := stages p w h n
  refine ⟨u,v,a,f,(valid _ _ _ _ _ (by rw [←Seal.begin];exact h)).mpr b,
    (Seal.when ..).mpr ⟨_,_,b,rfl⟩,?_⟩
  rw [unbounded p w h,Seal.alarm]
  rw [and_iff_right ((Seal.when ..).mpr ⟨_,_,b,rfl⟩),g,←a]
  exact Seal.raw b

theorem exactCompiled (n : Nat) :
    let q := target p
    let z := load p w
    ∃ u v, u.length=n ∧ v≠[] ∧
      compare q (Bell.phase q 0) z u v=true ∧
      Seal.Entry (run (input p w) (date q z u v)) ∧
      (Alarm (run (input p w) (date q z u v)) ↔
        q.marked (iterateSource next (initial q.prog z) n)) :=
  exactStep _ _ (endless p w) n

end Rule30.Rotor.Front.Pair.Compass.Sentinel
