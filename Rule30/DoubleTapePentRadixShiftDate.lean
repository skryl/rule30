import Rule30.DoubleTapePentRadixShiftFour

/-! Exact first alarm dates. An early low u consumes the remaining
word within two pairs. An early low v changes subsequent placement
and defers the decision until a second low v. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Tag (Alarm)
open Pair (bits)

def short : Data := (true,false)

namespace Schedule
variable (p : Schedule)

theorem stopped (a : Data) {k j : Nat} (z : p.packet a k=4) (l : k≤j) :
    p.packet a j=4 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction d with
  | zero => exact z
  | succ r ih => rw [Nat.add_succ,succ,ih,asleep]

def Due (k : Nat) := ∀r,p.packet full r=4 ↔ k≤r

theorem consecutive (k : Nat) (e : p.packet full k≠4) (z : p.packet full (k+1)=4) :
    p.Due (k+1) := by
  intro r
  constructor
  · intro h
    by_cases u : r≤k
    · exact False.elim (e (p.stopped _ h u))
    omega
  exact p.stopped _ z

theorem maintained (m : Nat) (q : ∀r,r<m → p.data r=full) :
    p.current full m=full := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [current,ih (fun r h => q _ (by omega)),q _ (by omega)]
    rfl

theorem tie (m : Nat) (q : ∀r,r<m → p.data r=full) (h : p.data m=(false,false)) :
    p.Due (2*m+2) := by
  apply p.consecutive (2*m+1)
  · rw [written,p.maintained m q,h]
    decide
  rw [show 2*m+1+1=2*(m+1) by omega,begin,current,p.maintained m q,h]
  rfl

theorem firstLowU (m : Nat) (q : ∀r,r<m → p.data r=full) (h : p.data m=(false,true)) :
    p.Due (2*m+4) := by
  rw [show 2*m+4=2*(m+1)+1+1 by omega]
  apply p.consecutive
  · rw [written,current,p.maintained m q,h]
    change out (false,true) _≠4
    simp only [out,store,left,middle,right,Bool.false_and,Bool.true_or]
    decide
  rw [show 2*(m+1)+1+1=2*(m+1+1) by omega,begin,current,current,p.maintained m q,h]
  change base (roll (false,true) _)=4
  simp only [base,roll,middle,right,Bool.false_and]
  rfl

theorem shortened {m n : Nat} (l : m<n) (q : ∀r,r<m → p.data r=full)
    (h : p.data m=short) (u : ∀r,m<r → r<n → (p.data r).2=true) :
    p.current full n=short := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show m+1≤n from l)
  clear l
  induction d with
  | zero =>
    rw [Nat.add_zero,current,p.maintained m q,h]
    rfl
  | succ r ih =>
    rw [Nat.add_succ,current,ih (fun i a b => u i a (by omega)),roll,middle,right,
      u _ (by omega) (by omega)]
    rfl

theorem secondLowV {m n : Nat} (l : m<n) (q : ∀r,r<m → p.data r=full)
    (h : p.data m=short) (u : ∀r,m<r → r<n → (p.data r).2=true)
    (v : (p.data n).2=false) :
    p.Due (2*n+1+(p.data n).1.toNat) := by
  have s := p.shortened l q h u
  cases e : (p.data n).1
  · change p.Due (2*n+1)
    apply p.consecutive
    · rw [begin,s];decide
    rw [written,s,out,e,v]
    rfl
  change p.Due (2*n+1+1)
  apply p.consecutive
  · rw [written,s,out,e,v]
    decide
  rw [show 2*n+1+1=2*(n+1) by omega,begin,current,s,roll,e,v]
  rfl

end Schedule

theorem Installed.due {p : Schedule} {x : Row} {k : Nat}
    (s : Installed x p full) (h : p.Due k) : Alarm x (anchor k) := by
  intro t
  have e : (∃r,t=anchor r ∧ p.packet full r=4) ↔ ∃j,t=anchor k+period*j := by
    constructor
    · rintro ⟨r,f,g⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ((h r).mp g)
      exact ⟨j,by unfold anchor at *;rw [Nat.mul_add] at f;omega⟩
    rintro ⟨j,w⟩
    exact ⟨k+j,by unfold anchor at *;rw [Nat.mul_add];omega,(h _).mpr (by omega)⟩
  exact ⟨(Station.Ready.vertical s t).trans e,(Station.Ready.spatial s t).trans e⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
