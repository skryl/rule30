import Rule30.TransitRouterChild

/-!
One independently loaded program bit selects which input enables
the next pulse. The input complements at every gate. An enabled
pulse increments the full unbounded register. The period is the
same for all choices of the three parameters.
-/
namespace Rule30.Transit.Router
open Ruler Panel
open HeadContact (Train)
open Junction (odd)

def rank (b d : Bool) (h : Nat) := 2*h+(d ^^ b).toNat

theorem parity (b d : Bool) (h : Nat) : odd (rank b d h)=(d ^^ b) := by
  unfold rank odd
  cases d ^^ b <;> simp [show (2*h+1)%2=1 by omega]

theorem increment (b d : Bool) (h : Nat) :
    rank b (!d) (h+(d ^^ b).toNat)=rank b d h+1 := by
  cases b <;> cases d <;> simp [rank] <;> omega

namespace Base
variable (s : Base) (b d : Bool) (h : Nat)

def tick (n : Nat) := s.p*(n+1)-1
def encode := frame (s.child b).e.seed (s.tick (rank b d h))

theorem next (n : Nat) : s.tick n+1=s.p*(n+1) :=
  Nat.sub_add_cancel (Nat.mul_pos s.positive (by omega))

theorem prepared_row :
    let x := s.encode b d h
    Matches x (frame s.e.seed s.r) s.j ∧
      x (s.j+1)=false ∧ x s.j=d ∧ x s.q=b ∧ frame x 1 s.q=(d ^^ b) := by
  have z := (s.live b _).before (s.next (rank b d h))
  rw [Junction.next,parity] at z
  have a : (!b ^^ !(d ^^ b))=d := by cases b <;> cases d <;> decide
  rw [a,Bool.not_not] at z
  exact ⟨z.2.2.2.2,z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩

theorem common (c a : Bool) (k : Nat) :
    Matches (s.encode b d h) (s.encode c a k) s.j :=
  (s.prepared_row b d h).1.join (s.prepared_row c a k).1.swap

theorem step :
    frame (s.encode b d h) s.p=s.encode b (!d) (h+(d ^^ b).toNat) := by
  rw [encode,← add,encode,increment]
  have a := s.next (rank b d h)
  have u : s.tick (rank b d h)+s.p=s.tick (rank b d h+1) := by
    have c := s.next (rank b d h+1)
    rw [Nat.mul_succ s.p (rank b d h+1)] at c
    omega
  rw [u]

theorem enabled (a : (d ^^ b)=true) :
    frame (s.encode b d h) 1=(s.child b).e.install h := by
  rw [encode,← add,s.next,rank,a,Train.install,Train.phase,s.child_period,
    Nat.mul_comm 2 s.p,Nat.mul_assoc]
  congr 2

theorem quiet (a : (d ^^ b)=false) :
    frame (s.encode b d h) 1 s.q=false ∧
    frame (s.encode b d h) (s.p+1)=(s.child b).e.install h := by
  refine ⟨(s.prepared_row b d h).2.2.2.2.trans a,?_⟩
  rw [add,s.step,a,Bool.toNat_false,Nat.add_zero]
  exact s.enabled b (!d) h
    ((show ∀ x y : Bool, (x ^^ y)=false → (!x ^^ y)=true by decide) d b a)

/-- Read any requested precision using only the present row. -/
def decode (x : Row) (m : Nat) :=
  let b := x s.q
  let d := x s.j
  let t := if d ^^ b then 1 else s.p+1
  (b,d,(s.child b).e.valueAt (frame x t) m)

theorem decoded (m : Nat) : s.decode (s.encode b d h) m=(b,d,h%2^m) := by
  have q := s.prepared_row b d h
  simp only [decode,q.2.2.1,q.2.2.2.1]
  cases a : (d ^^ b)
  · rw [if_neg (by decide : ¬false=true),(s.quiet b d h a).2,Train.installed]
  rw [if_pos rfl,s.enabled b d h a,Train.installed]

theorem unique (c a : Bool) (k : Nat) (u : s.encode b d h=s.encode c a k) :
    b=c ∧ d=a ∧ h=k := by
  have z := congrArg (fun x => s.decode x (h+k)) u
  have v : h+k<2^(h+k) := Nat.lt_two_pow_self
  simpa only [decoded,Nat.mod_eq_of_lt (show h<2^(h+k) by omega),
    Nat.mod_eq_of_lt (show k<2^(h+k) by omega),Prod.mk.injEq] using z

end Base
end Rule30.Transit.Router
