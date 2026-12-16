import Rule30.DoubleTapePentRadixTripleStreamDate

/-! Compare two independently supplied digit streams. The first
mismatch chooses one of two alarm phases. No comparison or first
mismatch index is computed by the physical encoding. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Tag (Quiet Alarm)

variable {x : Row} {p : Schedule}

theorem Installed.exact (s : Installed x p) (k : Nat) :
    Alarm x (anchor k) ↔ ∃m,p.failure m ∧ k=p.due m := by
  constructor
  · intro h
    have f := h.first
    have prior (m : Nat) (l : p.due m<k) : p.test m=true := by
      cases a : p.test m with
      | true => rfl
      | false =>
        exact False.elim ((f.2.2 (anchor (p.due m)) (by unfold anchor period;omega)).1
          ((s.dates _).1.mpr ⟨_,rfl,m,a,Nat.le_refl _⟩))
    obtain ⟨r,e,m,a,l⟩ := (s.dates _).1.mp f.1
    have w : k=p.due m := by
      have u : k=r := by unfold anchor period at e;omega
      by_cases v : p.due m<k
      · exact (Bool.false_ne_true (a.symm.trans (prior m v))).elim
      omega
    refine ⟨m,⟨a,fun j t => prior j ?_⟩,w⟩
    have u := p.interval m
    have v := p.interval j
    omega
  rintro ⟨m,a,rfl⟩
  exact s.first a

theorem Installed.quiet_iff (s : Installed x p) : Quiet x ↔ ∀m,p.test m=true := by
  refine ⟨?_,s.quiet⟩
  intro z m
  cases h : p.test m with
  | true => rfl
  | false =>
    exact False.elim ((z (anchor (p.due m))).1 ((s.dates _).1.mpr ⟨_,rfl,m,h,Nat.le_refl _⟩))

namespace Compare

def position {d : Nat} (a : 0<d) (m : Nat) : Fin d := ⟨m%d,Nat.mod_lt _ a⟩
def pair {d : Nat} (a : 0<d) (u v : Fin d → Bool) : Schedule :=
  ⟨9,fun m => (u (position a m),v (position a m))⟩
def mismatch {d : Nat} (u v : Fin d → Bool) (i : Fin d) :=
  u i≠v i ∧ ∀j,j<i → u j=v j
def date {d : Nat} (u : Fin d → Bool) (i : Fin d) :=
  anchor (3*i.val+if u i then 2 else 3)

variable {d : Nat} {a : 0<d} {u v : Fin d → Bool}

theorem periodic (a : 0<d) (u v : Fin d → Bool) : (pair a u v).Repeats d := by
  refine ⟨a,fun m => ?_⟩
  have e : position a (m+d)=position a m := Fin.ext (Nat.add_mod_right _ _)
  simp [pair,e]

theorem test (a : 0<d) (u v : Fin d → Bool) (m : Nat) :
    (pair a u v).test m=true ↔ u (position a m)=v (position a m) := by
  have h : ∀b c : Bool,eval 9 b c=true ↔ b=c := by decide
  exact h _ _

theorem same (s : Installed x (pair a u v)) : Quiet x ↔ u=v := by
  rw [s.quiet_iff]
  constructor
  · intro h
    funext i
    have q := (test a u v i.val).mp (h _)
    rwa [show position a i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at q
  rintro rfl m
  exact (test _ _ _ _).mpr rfl

theorem failed (a : 0<d) (u v : Fin d → Bool) (i : Fin d) :
    (pair a u v).failure i.val ↔ mismatch u v i := by
  have e : position a i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [Schedule.failure,Bool.eq_false_iff,test,e,mismatch,ne_eq,and_congr_right_iff]
  intro _
  constructor
  · intro h j l
    have q := h j.val l
    rwa [show position a j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at q
  intro h j l
  exact h _ (by change j%d<i.val;rw [Nat.mod_eq_of_lt (by omega)];exact l)

theorem first (s : Installed x (pair a u v)) (i : Fin d) :
    Alarm x (date u i) ↔ mismatch u v i := by
  rw [date,s.exact]
  constructor
  · rintro ⟨m,b,e⟩
    have q := (pair a u v).interval m
    have z : m=i.val := by split at e <;> omega
    exact (failed _ _ _ _).mp (z ▸ b)
  intro h
  refine ⟨i.val,(failed _ _ _ _).mpr h,?_⟩
  have e : position a i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [Schedule.due,Schedule.wait,Schedule.u,Schedule.v,pair,e]
  have q := h.1
  cases f : u i <;> cases g : v i <;> simp [f,g] at q ⊢

theorem experiment (a : 0<d) (u v : Fin d → Bool) :
    ∃e : Encoding,let y := e.row [true]
      Installed y (pair a u v) ∧ (Quiet y ↔ u=v) ∧
      (∀i,Alarm y (date u i) ↔ mismatch u v i) ∧
      (simulation (periodic a u v)).Rel (CTS.initial _ [true]) y := by
  obtain ⟨e,g⟩ := installation (periodic a u v)
  exact ⟨e,g,same g,first g,⟨_,0,g,rfl,rfl⟩⟩

end Compare
end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
