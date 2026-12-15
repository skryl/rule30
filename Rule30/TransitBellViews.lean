import Rule30.TransitStrideAlarm
import Rule30.CompassBellOrbit

/-!
Bell stores both the tape and a table payload in the phase of one
master trajectory. Sufficient zero padding hides the continuation,
the entire payload, and hence the appendants themselves, from the
unordered sets of movies at every scan depth. The same padding
threshold works for all tables and payloads.
-/
namespace Rule30.Transit.Stride.Chime
open Rotor.Front.Pair.Compass
open ForwardSlice (Walk)
open Plan (Target)
open Pulse (Word)
open Bell (armed launch body digit)

def Matching (p q : Target) := ∀ j, armed q j=armed p j

theorem matching {p q : Target} (size : q.prog.size=p.prog.size)
    (mark : q.mark.val=p.mark.val) : Matching p q := by
  intro j
  simp [armed,Bell.phase,Fin.ext_iff,size,mark]

theorem initial (p q : Target) (e : Matching p q) (j y : Nat) (v : Word) :
    body q y j (false::v)%13=body p 0 j [false]%13 := by
  have l := Bell.residue q y j (false::v)
  have r := Bell.residue p 0 j [false]
  rw [launch,Nat.mul_mod,Bell.alternates,e,List.head?_cons] at l
  rw [launch,Nat.mul_mod,Bell.alternates,List.head?_cons] at r
  have u := l.trans r.symm
  cases f : Bell.odd j <;> rw [f] at u <;> simp [Bell.sign] at u <;> omega

theorem aligned (p : Target) (n j : Nat) :
    ∃ c : Nat, ∀ q : Target, Matching p q → ∀ (y : Nat) (v : Word),
      ∃ d : Nat, body q y j (zeros n++v)=c+64^n*13*d := by
  induction n generalizing j with
  | zero =>
    refine ⟨body p 0 j [false]%13,?_⟩
    intro q e y v
    refine ⟨body q y j (false::v)/13,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,←initial p q e j y v,Nat.mod_add_div]
    rfl
  | succ n ih =>
    obtain ⟨c,a⟩ := ih (j+1)
    refine ⟨digit p j false (some false)+64*c,?_⟩
    intro q e y v
    obtain ⟨d,l⟩ := a q e y v
    have u : zeros (n+1)=false::zeros n := List.replicate_succ
    have b : digit q j false (zeros n++v).head?=digit p j false (some false) := by
      rw [zeros_eq,List.cons_append,List.head?_cons,digit,digit,Bell.cost,Bell.cost,e,e]
    refine ⟨d,?_⟩
    rw [u,List.cons_append,body,b,l,Nat.mul_add,Nat.pow_succ',Nat.add_assoc]
    simp only [Nat.mul_assoc]

def age (p : Target) (y : Nat) (w : Word) := 32*launch p y 0 w+1

theorem common (p q : Target) (e : Matching p q) (n y u : Nat) (v w : Word) :
    Common 26 n (age p y (zeros n++v)) (age q u (zeros n++w)) := by
  obtain ⟨c,g⟩ := aligned p n 0
  have h : 2^n ∣ 64^n := by
    rw [show 64=2^6 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨a,l⟩ := h
  have z (r : Target) (m : Matching p r) (s : Nat) (b : Word) :
      ∃ f, age r s (zeros n++b)=32*(c+1)+1+26*2^n*f := by
    obtain ⟨d,o⟩ := g r m s b
    refine ⟨16*a*d,?_⟩
    simp only [age,launch,Bell.unit,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,o,l]
    rw [Nat.add_right_comm c,Nat.mul_add,Nat.add_right_comm _ _ 1]
    congr 1
    rw [show 32=2*16 by decide,show 26=2*13 by decide]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  obtain ⟨f,h₁⟩ := z p (fun _ => rfl) y v
  obtain ⟨r,h₂⟩ := z q e u w
  exact ⟨_,f,r,h₁,h₂⟩

variable {d : Walk} {m z : Nat}

theorem hidden (h : Stays d) (a : Int) (clock : 0<m) (z : Nat) :
    ∃ N : Nat, ∀ n≥N, ∀ p q : Target, Matching p q → ∀ (y u : Nat) (v w : Word),
      views d a m z ((Bell.code p y).row (zeros n++v))=
      views d a m z ((Bell.code q u).row (zeros n++w)) := by
  have r : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  obtain ⟨N,g⟩ := equal r (by decide) (by decide) h a clock z
  refine ⟨N,?_⟩
  intro n b p q e y u v w
  rw [Bell.encoded,Bell.encoded,Bell.row,Bell.row,HeadPilot.live,HeadPilot.live]
  exact g _ _ ((common p q e n y u v w).reduce b)

theorem erased (p : Target) (y : Nat) (h : Stays d) (a : Int) (clock : 0<m) (z : Nat) :
    Erased (Bell.code p y).row d a m z := by
  obtain ⟨N,g⟩ := hidden h a clock z
  refine ⟨N,?_⟩
  intro n l w
  simpa only [List.append_nil] using g n l p p (fun _ => rfl) y y w []

theorem noLocal (p : Target) (h : Stays d) (a : Int) (clock : 0<m) (test : Sets z) :
    ¬(∀ w, Queue.Filter.Mark p w ↔ fires d a m test (Bell.input p w)) :=
  (erased p (Bell.program p) h a clock z).noLocal p test

end Rule30.Transit.Stride.Chime
