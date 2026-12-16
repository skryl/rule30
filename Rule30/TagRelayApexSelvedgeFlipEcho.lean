import Rule30.TagRelayApexSelvedgeFlip
import Rule30.TagRelayApexEcho

/-!
An exact account of individual samples in the two columns.
Every disagreement is one tick of one phase-five visit in the
remaining program, including the final read after all its commands.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Flip
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Echo (Audible)
set_option Elab.async false

def marks (i a : Nibble) := i=5 ↔ a≠5
def differences (cs : List Command) (i a : Nibble) (t : Nat) :=
  ∃u v : List Command,cs=u++v ∧ t=Sequence.size u+2115 ∧
    marks (Sequence.eval u i) (Sequence.eval u a)

variable {x y z : Row} {c k t : Nat} {cs pre post : List Command} {i a : Nibble}

private theorem xor (i a : Nibble) :
    decide (i=5)≠decide (a=5) ↔ marks i a := by
  by_cases e : i=5 <;> by_cases h : a=5 <;> simp [e,h,marks]

theorem closing (g : Ready x (finish c) i) (h : Ready y (finish c) a) (t : Nat) :
    run x t sensor≠run y t sensor ↔ t=2115 ∧ marks i a := by
  by_cases e : t=2115
  · subst t
    rw [signal (n:=1292+7*c) (y:=supply (carry c Fixed.lower)) g (by omega),
      signal (n:=1292+7*c) (y:=supply (carry c Fixed.lower)) h (by omega)]
    exact (xor _ _).trans ⟨fun q => ⟨rfl,q⟩,fun q => q.2⟩
  have q : run x t sensor=run y t sensor := by
    by_cases l : t≤offset c
    · rw [finish,show 1292+7*c=distance c+1 by unfold distance;omega] at g h
      exact home.compare (k:=c) (z:=1) (y:=Fixed.lower) g h (by unfold offset period at *;omega) e
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show offset c≤t by omega)
    rw [last g,last h]
  simp [q,e]

theorem advance {d : Command} (l : 2115<d.cost) :
    differences (d::cs) i a t ↔ if t<d.cost then t=2115 ∧ marks i a
    else differences cs (d.state i) (d.state a) (t-d.cost) := by
  constructor
  · rintro ⟨u,v,j,w,b⟩
    cases u with
    | nil =>
      rw [Sequence.size] at w
      rw [if_pos (by omega)]
      exact ⟨w,b⟩
    | cons f fs =>
      rw [List.cons_append] at j
      cases j
      rw [Sequence.size] at w
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,by omega,b⟩
  split
  · rintro ⟨rfl,q⟩
    exact ⟨[],_,rfl,rfl,q⟩
  rintro ⟨u,v,rfl,w,q⟩
  exact ⟨d::u,v,rfl,by rw [Sequence.size];omega,q⟩

theorem finite (g : Ready x (Sequence.lay cs (finish c)) i)
    (h : Ready y (Sequence.lay cs (finish c)) a) (ok : ∀d,d∈cs → Audible d) (t : Nat) :
    run x t sensor≠run y t sensor ↔ differences cs i a t := by
  induction cs generalizing x y i a t with
  | nil =>
    rw [Sequence.lay] at g h
    rw [closing g h]
    simp [differences,Sequence.eval,Sequence.size]
  | cons d ds ih =>
    have r := ok d List.mem_cons_self
    rw [Sequence.lay] at g h
    rw [advance r.1]
    split
    · by_cases z : t=2115
      · subst t
        rw [r.2.1 g,r.2.1 h]
        exact (xor _ _).trans ⟨fun q => ⟨rfl,q⟩,fun q => q.2⟩
      simp [z,r.2.2 g h (by omega) z]
    have z := ih (d.send g) (d.send h) (fun e p => ok e (List.mem_cons_of_mem d p)) (t-d.cost)
    rwa [←run_add,←run_add,Nat.add_sub_of_le (by omega)] at z

theorem relative (g : Installed x (plan pre k post) i)
    (ok : ∀d,d∈post → Audible d) (t : Nat) :
    trial x pre k (boundary pre k+t) sensor≠run x (boundary pre k+t) sensor ↔
      differences post (changed pre k i) (turn k (Sequence.eval pre i)) t := by
  rw [suffix,run_add]
  exact finite (cs:=post) (c:=adjust (plan pre k post)) (renewed g) (original g) ok t

theorem disagreement (g : Installed x (plan pre k post) i)
    (ok : ∀d,d∈post → Audible d) (t : Nat) :
    trial x pre k t sensor≠run x t sensor ↔
      ∃u v : List Command,post=u++v ∧ t=boundary pre k+Sequence.size u+2115 ∧
        marks (Sequence.eval u (changed pre k i)) (Sequence.eval u (turn k (Sequence.eval pre i))) := by
  by_cases l : t<boundary pre k
  · rw [preserved g (by omega)]
    constructor
    · exact fun n => False.elim (n rfl)
    · rintro ⟨_,_,_,h,_⟩
      omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [relative g ok s]
  simp only [differences,Nat.add_assoc,Nat.add_left_cancel_iff]

end Rule30.TagRelay.Apex.Selvedge.Flip
