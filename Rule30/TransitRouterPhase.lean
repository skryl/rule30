import Rule30.TransitRouterGap

/-!
Find a clock phase where the spare site is unchanged over one
period and its next ordinary tick is a controlled XOR. This uses
only the gap theorem and a search of fewer than two periods.
-/
namespace Rule30.Transit.Router.Base
open Ruler
open Junction (odd)

variable (s : Base)

def d (t : Nat) := frame s.e.seed t s.j
def u (t : Nat) := frame s.e.seed t (s.j+1)
def bit (t : Nat) := frame s.e.seed t s.q

def delta (t : Nat) := s.bit t ^^ s.bit (t+s.p)

theorem d_flip (t : Nat) : s.d (t+s.p)= !s.d t := (Junction.rays s.e).flip _ _

theorem u_same (t : Nat) : s.u (t+s.p)=s.u t :=
  ((Junction.rays s.e).shift s.i t).2 _ (by unfold j;omega)

theorem bit_twice (t : Nat) : s.bit (t+s.p+s.p)=s.bit t := by
  rw [bit,p,Nat.add_assoc,← twice]
  exact ((Junction.rays s.e).shift _ _).2 _ s.gap

theorem delta_same (t : Nat) : s.delta (t+s.p)=s.delta t := by
  rw [delta,delta,s.bit_twice,Bool.xor_comm]

theorem bit_step (t : Nat) : s.bit (t+1)=(s.bit t ^^ (s.d t || s.u t)) := by
  rw [bit,update,show s.q+1=s.j by unfold q;omega,show s.q+2=s.j+1 by unfold q;omega]
  rfl

theorem delta_step (t : Nat) : s.delta (t+1)=(s.delta t ^^ !s.u t) := by
  rw [delta,show t+1+s.p=t+s.p+1 by omega,s.bit_step,s.bit_step,s.d_flip,s.u_same,delta]
  exact (show ∀ a b c d : Bool,
    (a ^^ (b || c) ^^ (d ^^ (!b || c)))=(a ^^ d ^^ !c) by decide) _ _ _ _

private theorem zero : ∃ t<s.p, s.u t=false := by
  apply Classical.byContradiction
  intro h
  have flip (n : Nat) (le : n≤s.p) : s.d n=(s.d 0 ^^ odd n) := by
    induction n with
    | zero => simp [odd]
    | succ n ih =>
      have a : s.u n=true := (show ∀ a : Bool, a≠false → a=true by decide) _ (fun b => h ⟨n,by omega,b⟩)
      have b : s.d (n+1)= !s.d n := by
        rw [d,update,show frame s.e.seed n (s.j+1)=true from a,Bool.true_or,Bool.xor_true]
        rfl
      rw [b,ih (by omega),Junction.next]
      exact (show ∀ a b : Bool, (!(a ^^ b))=(a ^^ !b) by decide) _ _
  have a := flip s.p (Nat.le_refl _)
  have b := s.d_flip 0
  rw [Nat.zero_add] at b
  rw [b,odd,s.even,decide_eq_false (by decide : ¬0=1),Bool.xor_false] at a
  exact (show ∀ a : Bool, (!a)≠a by decide) _ a

def Slot (t : Nat) := s.delta t=false ∧ s.u t=false

instance (t : Nat) : Decidable (s.Slot t) := by unfold Slot;infer_instance

theorem available : ∃ t<2*s.p, s.Slot t := by
  obtain ⟨z,b,v⟩ := s.zero
  apply Classical.byContradiction
  intro h
  have a : s.delta z=true := (show ∀ a : Bool, a≠false → a=true by decide) _ fun l => h ⟨z,by omega,l,v⟩
  have f (k : Nat) (le : z+1≤k) (hi : k≤z+s.p) : s.delta k=false := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases l : z=k
      · rw [← l,s.delta_step,a,v];rfl
      have d := ih (by omega) (by omega)
      have u : s.u k=true := (show ∀ a : Bool, a≠false → a=true by decide) _ fun m => h ⟨k,by omega,d,m⟩
      rw [s.delta_step,d,u];rfl
  have c := f (z+s.p) (by omega) (Nat.le_refl _)
  rw [s.delta_same,a] at c
  contradiction

def find : Nat → Nat
  | 0 => 0
  | n+1 => if s.Slot n then n else find n

def r := s.find (2*s.p)

theorem found : s.r<2*s.p ∧ s.Slot s.r := by
  suffices h : ∀ n, (∃ t<n, s.Slot t) → s.find n<n ∧ s.Slot (s.find n) from
    h _ s.available
  intro n
  induction n with
  | zero => rintro ⟨t,l,_⟩;omega
  | succ n ih =>
    rintro ⟨t,l,h⟩
    rw [find]
    split
    · exact ⟨by omega,by assumption⟩
    next no =>
      have ne : t≠n := fun eq => no (eq ▸ h)
      have a := ih ⟨t,by omega,h⟩
      exact ⟨by omega,a.2⟩

def stage (b : Bool) := if s.d s.r=b then s.r+s.p else s.r

theorem aligned (b : Bool) :
    s.stage b<3*s.p ∧ s.Slot (s.stage b) ∧ s.d (s.stage b)= !b := by
  obtain ⟨u,q,z⟩ := s.found
  rw [stage]
  split
  next h => exact ⟨by omega,⟨(s.delta_same _).trans q,(s.u_same _).trans z⟩,by rw [s.d_flip,h]⟩
  next h => exact ⟨by omega,⟨q,z⟩,(show ∀ a b : Bool, a≠b → a= !b by decide) _ _ h⟩

end Rule30.Transit.Router.Base
