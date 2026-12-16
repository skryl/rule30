import Rule30.CopperGuardReceiver

/-!
The first received control is the packet installed by the first
marked read. Its ordinal depends only on the total number of
packets already present or produced before that read.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Seal (state)
open Siren (Tape plain First after add)

variable (p : Target) (w : Word)

theorem remaining (v : Word) (suffix : Tape) (j m : Nat) (g : m<v.length) :
    ∃ b u, after (packet p j (plain v++suffix)) (4*m)=packet p (j+m) (some b::u) := by
  induction m generalizing j v suffix with
  | zero =>
    cases v with
    | nil => contradiction
    | cons b v => exact ⟨b,plain v++suffix,rfl⟩
  | succ m ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      change ∃ a u, after (packet p j (some b::(plain v++suffix))) _=_
      rw [show 4*(m+1)=4+4*m by omega,add _ 4,cycle,List.append_assoc,
        show j+(m+1)=j+1+m by omega]
      exact ih v _ _ (by rw [List.length_cons] at g;omega)

theorem returned (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, after (initial p.prog w) i=state p i (true::v) ∧
      after (start p w) (4*(i+1))=packet p (i+1) (plain v++[none]) := by
  rw [Seal.begin] at h ⊢
  obtain ⟨v,e,f⟩ := reaches p 0 w i h
  rw [Nat.zero_add] at e f
  have a := h.1
  rw [e] at a
  rw [source,Nat.mul_succ,add,f,cycle,Siren.write,Siren.signal a]
  exact ⟨v,e,rfl⟩

theorem firstRing (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, after (initial p.prog w) i=state p i (true::v) ∧
      let M := i+1+v.length
      (∃ t, At p w (4*M) t ∧ ∀ n, Ring p w M t n) ∧
      (∀ m<M, ∀ t, At p w (4*m) t → ∀ n, ¬Ring p w m t n) := by
  obtain ⟨v,e,g⟩ := returned p w i h
  obtain ⟨z,d⟩ := pass p (plain v) [none] (i+1)
  rw [show (plain v).length=v.length by simp [plain]] at d
  have f : (after (start p w) (4*(i+1+v.length))).tape=render (none::z) := by
    rw [Nat.mul_add,add,g,d];rfl
  obtain ⟨t,k⟩ := Siren.complete (ready p w) (m:=4*(i+1+v.length)) (by
    rw [f,render,letter,flag];simp)
  refine ⟨v,e,⟨t,k,fun n => (link p w k n).mpr ((emitted p w k f n).mpr rfl)⟩,?_⟩
  intro m l a b n r
  have s := (link p w b n).mp r
  obtain ⟨j,y,q⟩ := genuine p w b s
  have c : i≤j := Nat.le_of_not_gt (fun u => h.2 _ u q)
  obtain ⟨u,z',x⟩ := remaining p v [none] (i+1) (m-(i+1)) (by omega)
  have F : (after (start p w) (4*m)).tape=render (some u::z') := by
    rw [show 4*m=4*(i+1)+4*(m-(i+1)) by omega,add,g,x];rfl
  have := (emitted p w b F n).mp s
  cases this

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
