import Rule30.TrackSeedMessage

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

def digit (b : Bool) := 4+2*b.toNat

/-- Zero-based index of a packet accepted by n stationary elements
starting at lab site -i. Each element selects one residue modulo
eight using its single time-zero bit. -/
def ticket (x : Row) (i : Nat) : Nat → Nat → Nat
  | 0,k => k
  | n+1,k => digit (x (-↑i))+8*ticket x (i+1) n k

theorem slot (b : Bool) (n : Nat) :
    n%8=digit b ↔ ∃k,n=digit b+8*k := by
  constructor
  · intro l;exact ⟨n/8,by omega⟩
  rintro ⟨k,rfl⟩;cases b <;> simp [digit] <;> omega

theorem earlier (x : Row) (i n k : Nat) : ticket x i n 0≤ticket x i n k := by
  induction n generalizing i with
  | zero => simp [ticket]
  | succ n ih => have := ih (i+1);rw [ticket,ticket];omega

def Reads (x : Row) (i : Nat) (v : Word) :=
  ∀j,∀l : j<v.length,x (-↑(i+j))=v[j]

theorem opening {x : Row} {i : Nat} {u : Word} (g : Reads x i u) :
    ticket x i u.length 0=body u := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih =>
    have z : x (-↑i)=b := g 0 (by simp)
    have v : Reads x (i+1) u := by
      intro j l
      rw [show i+1+j=i+(j+1) by omega]
      exact g (j+1) (by simp [l])
    rw [List.length_cons,ticket,z,ih v,Queue.body,digit]

def FirstAge (u : Word) (a : Nat) :=
  ∃k,a=1+ticket (input u) 0 u.length k ∧
    ∀j,a≤1+ticket (input u) 0 u.length j

theorem activated (u : Word) (a : Nat) : FirstAge u a ↔ a=epoch u := by
  have h : Reads (input u) 0 u := by
    intro i l;rw [Nat.zero_add];exact data u i l
  have y : epoch u=1+ticket (input u) 0 u.length 0 := by
    rw [opening h,epoch,Queue.formula];omega
  rw [y]
  constructor
  · rintro ⟨k,g,v⟩
    have := earlier (input u) 0 u.length k
    have := v 0;omega
  rintro rfl
  exact ⟨0,rfl,fun j => Nat.add_le_add_left (earlier _ _ _ _) _⟩

end Rule30.TrackSeed
