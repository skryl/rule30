import Rule30.CompassGrowthCounterArms

/-!
The low arm can be shut down by a single symbolically calculated
threshold. On a live low input this threshold matters exactly at
a zero DECX. A previously halted run cannot be revived.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms

variable {k : Nat} {p : Program k} (m : Money)

def Allowed (p : Program k) (m : Money) (i : Nat) (b : Bool) :=
  b=false → slot k i=slot k 0 ∨ used p i≤m.x

def label (s : State k) : Bool :=
  match s.pc with
  | none => false
  | some (_,b) => b

structure Good (p : Program k) (m : Money) (i : Nat) (s : State k) : Prop where
  live : s.pc≠none → s=candidate p m i (label s) ∧ Allowed p m i (label s)
  dark : s.pc=none → m.x<used p i

theorem low (s : State k) (e : s.pc=none) : label s=false := by rw [label,e]

theorem other (i : Nat) (b : Bool) (w : route p m i b≠b) :
    slot k (i+1)=slot k 0 := by
  apply last
  by_cases a : (slot k i).val=k
  · exact a
  exact False.elim (w (by rw [route,pick,if_neg a]))

namespace Valid
variable (h : Valid p)
include h

theorem empty (i : Nat) : (profile (ops p false) i).x.credit=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have l := h.left (slot k i)
    rw [profile]
    cases a : ops p false (slot k i) <;> simp_all [Pairing.proceed,Offset.dec]

theorem plus (i : Nat) :
    used p (i+1)=if ops p false (slot k i)=.decX then used p i+1 else used p i := by
  rw [used,profile]
  cases a : ops p false (slot k i) <;>
    simp [Pairing.proceed,Offset.inc,Offset.dec,used,h.empty]

theorem monotone (i : Nat) : used p i≤used p (i+1) := by
  rw [h.plus];split <;> omega

theorem released (i : Nat) (b : Bool) :
    release p m i b=true ↔ b=false ∧ ops p false (slot k i)=.decX ∧ m.x≤used p i := by
  cases b
  · by_cases a : ops p false (slot k i)=.decX
    · simp [release,exit,flag,a,Op.flag,memory,Pairing.get,Offset.get,h.empty,used]
      omega
    simp [release,exit,a]
  simp [release,exit]

theorem disables (i : Nat) (b : Bool) (d : release p m i b=true) :
    m.x<used p (i+1) ∧ transition p m i b=false := by
  obtain ⟨rfl,a,f⟩ := (h.released m i b).mp d
  have e : m.x<used p (i+1) := by rw [h.plus,if_pos a];omega
  exact ⟨e,by simp [transition,e]⟩

theorem permits (i : Nat) (b : Bool) (a : Allowed p m i b) (d : release p m i b≠true) :
    transition p m i b=route p m i b ∧ Allowed p m (i+1) (route p m i b) := by
  have f : b=false → used p (i+1)≤m.x := by
    rintro rfl
    rw [h.plus]
    split
    · rename_i u
      exact Nat.lt_of_not_ge (fun j => d ((h.released m i false).mpr ⟨rfl,u,j⟩))
    rename_i u
    rcases a rfl with g|g
    · rw [g] at u;exact False.elim (u h.guard)
    exact g
  constructor
  · cases b
    · have u := f rfl
      simp [transition,Nat.not_lt.mpr u]
    rfl
  intro e
  by_cases g : route p m i b=b
  · exact .inr (f (g.symm.trans e))
  exact .inl (other m i b g)

end Valid
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
