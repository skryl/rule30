import Rule30.BobbinLogicReturnCyclerTwinPulsePair

/-! Finite checks of the successive thresholds on the same small
source program. Only the input count and the front bank size vary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (rep)
set_option Elab.async false

def check (x : Profile) : List (Nat × Digit) → Bool
  | [] => true
  | (e,d)::r =>
    let q := (Exact.sendFast 0 x.labels).write
    x.order == e && q == d &&
      if q≠0 ∧ r.length=1 then r == [(x.order+1,phase (Exact.sendFast 0 x.labels).ones.length)]
      else check ⟨x.order+(if q=0 then 0 else 1),
        (Exact.sendFast 1 (rep x.labels (if q=0 then 1 else 5))).ones⟩ r

theorem sound {rows : List (Nat × Digit)} {s t k : Nat} {d : Digit}
    (h : check (profile s) rows=true) (e : rows[t]?=some (k,d)) :
    (profile (s+t)).order=k ∧ delta (profile (s+t)).labels=d := by
  induction rows generalizing s t with
  | nil => simp at e
  | cons a w ih =>
    obtain ⟨i,j⟩ := a
    simp only [check,Exact.sendFast.eq,Bool.and_eq_true,beq_iff_eq] at h
    cases t with
    | zero =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact h.1
    | succ t =>
      simp only [List.getElem?_cons_succ] at e
      rw [show s+(t+1)=s+1+t by omega]
      have g := h.2
      split at g
      · rename_i b
        rw [beq_iff_eq] at g
        rw [g] at e
        cases t with
        | zero =>
          simp at e
          obtain ⟨rfl,rfl⟩ := e
          have z := pair (t:=s) b.1
          exact ⟨z.1,z.2.1⟩
        | succ t => simp at e
      exact ih (s:=s+1) g e

def book : List (Nat × Digit) :=
  [(0,0),(0,1),(1,2),(2,0),(2,0),(2,0),(2,0),(2,3),(3,3),(4,0),(4,0),(4,3),(5,3)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 80000 in
theorem checked : check (profile 0) book=true := by decide +kernel

theorem six {t e : Nat} {d : Digit} (a : book[t]?=some (e,d)) (b : d≠0)
    (k m : Nat) (u : ¬5 ∣ m) : first k (5^e*m) t (2+phase m*d) := by
  obtain ⟨h,g⟩ := sound checked a
  rw [Nat.zero_add] at h g
  have v := trigger (t:=t) k m (g ▸ b) u
  rw [width,h,g] at v
  exact v

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
