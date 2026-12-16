import Rule30.DoubleTapePentRadixTripleStreamVisit

/-! One enabled write and two deletions form a three-turn cycle.
The gate result of the last write determines whether the next pair
is admitted. Empty is absorbing for arbitrary future data. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Pair (bits digits)
open Hub (first)

structure Schedule where
  table : Gate
  data : Nat → Data

namespace Schedule

def u (p : Schedule) (m : Nat) := (p.data m).1
def v (p : Schedule) (m : Nat) := (p.data m).2
def test (p : Schedule) (m : Nat) := eval p.table (p.u m) (p.v m)
def live (p : Schedule) : Nat → Bool
  | 0 => true
  | m+1 => p.live m && p.test m

def operations (p : Schedule) : Station.Program := fun n =>
  if n%3=0 then block p.table (p.data (n/3)) else Triple.control Tag.pop
def packet (p : Schedule) (k : Nat) := state (Station.maps p.operations) 0 0 k

def Repeats (p : Schedule) (d : Nat) := 0<d ∧ ∀m,p.data (m+d)=p.data m

variable (p : Schedule)

theorem periodic {d : Nat} (a : p.Repeats d) : Station.Repeats p.operations 0 (3*d) := by
  refine ⟨Nat.mul_pos (by decide) a.1,fun k _ => ?_⟩
  rw [operations,operations,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),a.2]

theorem phase0 (m : Nat) : p.operations (3*m)=block p.table (p.data m) := by
  rw [operations,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]

theorem phase1 (m : Nat) : p.operations (3*m+1)=Triple.control Tag.pop := if_neg (by omega)
theorem phase2 (m : Nat) : p.operations (3*m+2)=Triple.control Tag.pop := if_neg (by omega)

theorem succ (k : Nat) : p.packet (k+1)=(p.operations k).next (p.packet k) := by
  rw [packet,state,Nat.zero_add]
  rfl

private theorem drop (i : Value) : (Triple.control Tag.pop).next i=advance Tag.pop i := rfl

private theorem full (g : Gate) (d : Data) (h : Bool) :
    (block g d).next (bits h false false)=store g h d.1 d.2 := by
  change write g d (bits h false false)=_
  rw [write,(digits _ _ _).1]

theorem begin (m : Nat) : p.packet (3*m)=bits (p.live m) false false := by
  induction m with
  | zero => rw [live];rfl
  | succ m ih =>
    rw [Nat.mul_succ,succ,succ,succ,ih,phase0,phase1,phase2,full,drop,drop,store,
      Tag.erase,Tag.erase,live]
    rfl

theorem written (m : Nat) :
    p.packet (3*m+1)=bits (p.live m && p.u m) (p.live m && p.v m) (p.live (m+1)) := by
  rw [succ,begin,phase0,full,store,live]
  rfl

theorem moved (m : Nat) :
    p.packet (3*m+2)=bits (p.live m && p.v m) (p.live (m+1)) false := by
  rw [succ,written,phase1,drop,Tag.erase]

theorem prior (m : Nat) : p.live m=false ↔ ∃j,j<m ∧ p.test j=false := by
  induction m with
  | zero => simp [live]
  | succ m ih =>
    rw [live,Bool.and_eq_false_iff,ih]
    constructor
    · rintro (⟨j,l,q⟩|q)
      · exact ⟨j,by omega,q⟩
      exact ⟨m,by omega,q⟩
    rintro ⟨j,l,q⟩
    by_cases e : j=m
    · exact Or.inr (e ▸ q)
    exact Or.inl ⟨j,by omega,q⟩

end Schedule

def Installed (x : Row) (p : Schedule) := Station.Ready x p.operations 0 0

theorem installation {p : Schedule} {d : Nat} (a : p.Repeats d) :
    ∃e : Encoding,Installed (e.row [true]) p := by
  obtain ⟨e,h⟩ := Station.periodic (p.periodic a)
  exact ⟨e,h _⟩

variable {p : Schedule} {x : Row}

theorem Installed.after (s : Installed x p) (k : Nat) :
    Station.Ready (orbit x k) p.operations k (p.packet k) := by
  have h := Station.Ready.after s k
  rwa [Nat.zero_add] at h

theorem Installed.start (s : Installed x p) (m : Nat) :
    Visit (orbit x (3*m)) (bits (p.live m) false false) p.table (p.data m)
      (Station.deck p.operations (3*m+1)) := by
  have h := (s.after (3*m)).round
  rw [p.begin,p.phase0] at h
  exact h

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
