import Rule30.ForwardLoomMedianRounds

/-! Every tape in the family has the same terminal command
ordinal. The head at that command is the generated comparison
bit. The rest of the queue differs only at the next bit. -/
namespace Rule30.ForwardLoom.Median
open Sieve (Bits token)
open Sieve.Token

def work : Nat → Nat
  | 0 => 0
  | d+1 => cost (d+1)+work d

def index (d : Nat) := size d+work d+22
def suffix := List.replicate 20 false ++ token U ++ token C
def payload (b : Bool) := b::(!b)::suffix
def finish (b : Bool) := atPhase 22 (payload b)
def choice (u v : Bits) := decide (u.count true=v.count true)

theorem last (b : Bool) : Walk (stage 0 1 b) 22 (finish b) := by
  have g := check 0 (token U++token C++[false,false]) (by decide +kernel)
  cases b
  · exact g (false::true::(List.replicate 20 false++token U))
  exact g (true::false::(List.replicate 20 false++token U))

theorem marked (b : Bool) : Mark (finish b) ↔ b=true := by
  refine ⟨fun h => Option.some.inj h.2,?_⟩
  rintro rfl
  exact ⟨rfl,rfl⟩

variable {m d j : Nat} {u v : Bits}

theorem passAt (h : radius d m) (b : Bool) (l : j≤d) :
    ∃ n c, radius j n ∧ (n=3^j ∧ c=true ↔ m=3^d ∧ b=true) ∧
      Walk (stage d m b) (work d-work j) (stage j n c) ∧ work j≤work d := by
  induction d generalizing m b with
  | zero =>
    rw [show j=0 by omega,Nat.sub_self]
    exact ⟨m,b,h,Iff.rfl,⟨rfl,by intro _ e;omega⟩,Nat.le_refl _⟩
  | succ d ih =>
    rcases Nat.lt_or_eq_of_le l with e|rfl
    · obtain ⟨f,r⟩ := rounding h b
      obtain ⟨n,c,a,w,z,g⟩ := ih f (retain m b) (by omega)
      rw [work,show cost (d+1)+work d-work j=cost (d+1)+(work d-work j) by omega]
      exact ⟨n,c,a,w.trans r,(reduce h b).compose z,by omega⟩
    rw [Nat.sub_self]
    exact ⟨m,b,h,Iff.rfl,⟨rfl,by intro _ e;omega⟩,Nat.le_refl _⟩

theorem generated (h : Fits d u v) (l : j≤d) :
    ∃ n c, radius j n ∧ (n=3^j ∧ c=true ↔ u.count true=v.count true) ∧
      Walk (beginAt d u v) (size d+(work d-work j)) (stage j n c) := by
  obtain ⟨n,c,a,w,z,_⟩ := passAt (totals h).1 true l
  simp only [eq_self,and_true,(totals h).2.2] at w
  exact ⟨n,c,a,w,(first h).compose z⟩

theorem common (h : Fits d u v) :
    Walk (beginAt d u v) (size d+work d) (stage 0 1 (choice u v)) := by
  obtain ⟨n,c,a,e,g⟩ := generated h (j:=0) (by omega)
  rw [radius,Nat.pow_zero] at a
  simp only [show n=1 by omega,Nat.pow_zero,eq_self,true_and] at e
  have r : c=choice u v := by
    unfold choice
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact e)
  rw [work,Nat.sub_zero,show n=1 by omega,r] at g
  exact g

theorem walk (h : Fits d u v) :
    Walk (beginAt d u v) (index d) (finish (choice u v)) :=
  (common h).compose (last _)

theorem accepted (h : Fits d u v) :
    Mark (At (beginAt d u v) (index d)) ↔ u.count true=v.count true := by
  rw [(walk h).1,marked,choice,decide_eq_true_eq]

theorem denied (h : Fits d u v) (l : u.count true≠v.count true) :
    Safe (beginAt d u v) := by
  apply safe_back (common h)
  rw [choice,decide_eq_false l]
  exact absent _ _

theorem source (h : Fits d u v) : Reaches (beginAt d u v) ↔ u.count true=v.count true := by
  constructor
  · rintro ⟨j,a⟩
    exact Classical.byContradiction fun z => (denied h z j).1 a
  exact fun z => ⟨_,(accepted h).mpr z⟩

theorem live (h : Fits d u v) {i : Nat} (l : i≤index d) :
    ¬CTS.halted (At (beginAt d u v) i) := by
  rcases Nat.lt_or_eq_of_le l with a|rfl
  · exact (walk h).live (by exact List.cons_ne_nil _ _) _ a
  rw [(walk h).1]
  exact List.cons_ne_nil _ _

end Rule30.ForwardLoom.Median
