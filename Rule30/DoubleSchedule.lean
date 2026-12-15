import Rule30.DoubleScheduleMask

/-! The schedule API for the physical controller's original table. -/
namespace Rule30.Double.State

def atTime (s : State) (t : Int) : State := Mask.atTime Mask.base s t

theorem atTime_block (s : State) (q : Int) :
    s.atTime (32*q)=⟨s.a,s.b-30*q,s.c-16*q⟩ := Mask.atTime_block Mask.base s q

@[simp] theorem atTime_zero (s : State) : s.atTime 0=s := Mask.atTime_zero Mask.base s

theorem atTime_succ (s : State) (t : Int) :
    s.atTime (t+1)=(s.atTime t).next := Mask.atTime_succ Mask.base s t

theorem atTime_pred (s : State) (t : Int) :
    s.atTime (t-1)=(s.atTime t).prev := Mask.atTime_pred Mask.base s t

theorem atTime_add (s : State) (i j : Int) :
    (s.atTime i).atTime j=s.atTime (i+j) := Mask.atTime_add Mask.base s i j

@[simp] theorem atTime_one (s : State) : s.atTime 1=s.next := Mask.atTime_one Mask.base s

theorem next_atTime (s : State) (t : Int) :
    s.next.atTime t=s.atTime (t+1) := Mask.step_atTime Mask.base s t

theorem prev_atTime (s : State) (t : Int) :
    s.prev.atTime t=s.atTime (t-1) := Mask.prev_atTime Mask.base s t

theorem atTime_nat (s : State) (n : Nat) :
    s.atTime ↑n=iterateSource next s n := Mask.atTime_nat Mask.base s n

def firstB (s : State) := Mask.firstB Mask.base s
def lastB (s : State) := Mask.lastB Mask.base s
def firstC (s : State) := Mask.firstC Mask.base s
def lastC (s : State) := Mask.lastC Mask.base s

theorem b_interval (s : State) :
    s.firstB ≤ s.lastB ∧
      ∀ i, (s.atTime i).b=0 ↔ s.firstB ≤ i ∧ i ≤ s.lastB := Mask.b_interval Mask.base s

theorem c_interval (s : State) :
    s.firstC ≤ s.lastC ∧
      ∀ i, (s.atTime i).c=0 ↔ s.firstC ≤ i ∧ i ≤ s.lastC := Mask.c_interval Mask.base s

theorem exists_b_zero (s : State) : ∃ t, (s.atTime t).b=0 := Mask.exists_b_zero Mask.base s

theorem exists_c_zero (s : State) : ∃ t, (s.atTime t).c=0 := Mask.exists_c_zero Mask.base s

def first (s : State) := Mask.first Mask.base s
def last (s : State) := Mask.last Mask.base s

theorem first_le_last (s : State) : s.first ≤ s.last := Mask.first_le_last Mask.base s

theorem first_active (s : State) : (s.atTime s.first).tag ≠ 0 := Mask.first_active Mask.base s

theorem last_active (s : State) : (s.atTime s.last).tag ≠ 0 := Mask.last_active Mask.base s

theorem bounds {s : State} {t : Int} (h : (s.atTime t).tag ≠ 0) :
    s.first ≤ t ∧ t ≤ s.last := Mask.bounds (m:=Mask.base) h

theorem first_atTime (s : State) (t : Int) :
    (s.atTime t).first=s.first-t := Mask.first_atTime Mask.base s t

theorem last_atTime (s : State) (t : Int) :
    (s.atTime t).last=s.last-t := Mask.last_atTime Mask.base s t

theorem first_next (s : State) : s.next.first=s.first-1 := Mask.first_step Mask.base s

theorem last_next (s : State) : s.next.last=s.last-1 := Mask.last_step Mask.base s

theorem atTime_diff {s r : State} (ha : s.a=r.a) (t : Int) :
    (s.atTime t).b - (r.atTime t).b = s.b-r.b ∧
    (s.b=r.b → (s.atTime t).c - (r.atTime t).c = s.c-r.c) := Mask.atTime_diff Mask.base ha t

theorem eq_of_common_zeros {s r : State} (ha : s.a=r.a)
    (hb : ∃ t, (s.atTime t).b=0 ∧ (r.atTime t).b=0)
    (hc : ∃ t, (s.atTime t).c=0 ∧ (r.atTime t).c=0) : s=r :=
  Mask.eq_of_common_zeros (m:=Mask.base) ha hb hc

theorem eq_of_a_tag {s r : State} (ha : s.a=r.a)
    (ht : ∀ t, (s.atTime t).tag=(r.atTime t).tag) : s=r :=
  Mask.eq_of_a_tag (m:=Mask.base) ha ht

end Rule30.Double.State
