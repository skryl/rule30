import Rule30.RingChoiceTap

/-!
After making the local truth tables uniform, one of the two sample
times must give a genuine controlled operation. The data selects
whether toggling the independent control changes the raw output bit.
All sign adjustments are fixed before the inputs are chosen.
-/
namespace Rule30.RingChoice
open Box
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Pair

structure Signs where
  offset : Bool
  high : Bool
  input : Bool
  target : Bool

def Signs.code (s : Signs) (v : Bool) := if v then s.high else !s.high

def Realizes (t : Bool → Pair) (s : Signs) :=
  ∀v b c,(t (s.code v) s.offset (b ^^ s.input) ^^ (c ^^ s.target))=((v && b) ^^ c)

theorem differs (t : Bool → Pair) (l : ∀v,(t v).switches=(!v)) :
    ∃h q,(t q).dep h=true ∧ (t (!q)).dep h=false := by
  have a : ∃h,(t false).dep h≠(t true).dep h := by
    apply Classical.byContradiction
    intro u
    have e h := Classical.byContradiction (fun p => u ⟨h,p⟩)
    have r := l false
    have p := l true
    unfold switches at r p
    rw [e false,e true,p] at r
    contradiction
  obtain ⟨h,e⟩ := a
  cases p : (t false).dep h <;> cases q : (t true).dep h
  · exact (e (p.trans q.symm)).elim
  · exact ⟨h,true,q,p⟩
  · exact ⟨h,false,p,q⟩
  exact (e (p.trans q.symm)).elim

theorem calibrate (t : Bool → Pair) (l : ∀v,(t v).switches=(!v)) :
    ∃s,Realizes t s := by
  obtain ⟨h,q,u,v⟩ := differs t l
  have along (b : Bool) : t q h b=(b ^^ t q h false) := by
    unfold dep at u
    cases b <;> cases e : t q h false <;> cases f : t q h true <;> simp [e,f] at *
  have flat (b : Bool) : t (!q) h b=t (!q) h false := by
    unfold dep at v
    cases b <;> cases e : t (!q) h false <;> cases f : t (!q) h true <;> simp [e,f] at *
  let target := t (!q) h false
  refine ⟨⟨h,q,t q h false ^^ target,target⟩,?_⟩
  intro x b c
  cases x <;> simp only [Signs.code,if_true,Bool.false_eq_true,if_false]
  · rw [flat];unfold target
    cases b <;> cases c <;> cases t (!q) h false <;> rfl
  rw [along]
  cases b <;> cases c <;> cases t q h false <;> cases target <;> rfl

end Pair

noncomputable section
variable {n k : Nat}

structure Bank (g : Port RingScan.single n) (k : Nat) where
  ix : List Nat
  sorted : ix.Pairwise (·<·)
  length : ix.length=k
  bound : ∀j∈ix,j<n
  value : Bool → Pair
  marks : ∀ w : Word,w.length=k → ∃x,ix.map (Box.get x)=w ∧
    ∀j∈ix,g.pair x g.epoch j=value (Box.get x j)

def colors : Bound Pair := Bound.two.table (Bound.two.table Bound.two)

theorem bank_exists (k : Nat) :
    ∃ n,∃g : Port RingScan.single n,Nonempty (Bank g k) := by
  obtain ⟨n,p,h⟩ := select colors k
  obtain ⟨g⟩ := existsPort RingScan.single n p
  obtain ⟨ix,t,o,a,l,w⟩ := h (fun x => g.pair x g.epoch)
  exact ⟨n,g,⟨ix,o,a,l,t,w⟩⟩

namespace Bank
variable {g : Port RingScan.single n} (r : Bank g k)

theorem truth (p : 0<k) (v : Bool) : (r.value v).switches=(!v) := by
  obtain ⟨x,u,w⟩ := r.marks (List.replicate k v) (by simp)
  obtain ⟨j,mem⟩ := List.exists_mem_of_ne_nil r.ix (by intro h;have := r.length;simp [h] at this;omega)
  have t := List.mem_map_of_mem (f:=Box.get x) mem
  rw [u] at t
  have a : Box.get x j=v := (List.mem_replicate.mp t).2
  rw [←a,←w j mem,g.phase x (r.bound _ mem)]

end Bank
end
end Rule30.RingChoice
