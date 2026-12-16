import Rule30.WatchHeadCanalTwinGateHoldTable

/-! Incoming requests have a nine-bit signature. One low at time 0
and two more at time 6 reproduce the signature at time 13. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
open Packet Plan.Packed Meter.Thirteen
set_option Elab.async false

def Loaded (x : Row) := Lower x 0 11 ∧ Has x 1 9 0x16e
def Ready (x : Row) := Lower x 0 17 ∧ Has x 1 9 0xdb
def veto (x : Row) : Row := fun j => if j=6 then false else x j
def shield (x : Row) : Row := fun j => if j=10 ∨ j=11 then false else x j
def midway (x : Row) := run (veto x) 6
def again (x : Row) := run (shield (midway x)) 7

variable {x : Row} {p n : Nat} {d : Nat → Stage}

theorem follow (r : Lower x 0 p) (s : (d 0).holds x 0)
    (v : ∀i : Fin n,(d i.val).valid (d (i.val+1)) (p+i.val)=true) :
    trace x 0 p n ∧ (d n).holds (run x n) 0 := by
  have h (j : Nat) (e : j≤n) : Lower (run x j) 0 (p+j) ∧ (d j).holds (run x j) 0 := by
    induction j with
    | zero => exact ⟨r,s⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      exact (Stage.advance a b (v ⟨j,e⟩)).2
  refine ⟨⟨?_,(h n (Nat.le_refl n)).1⟩,(h n (Nat.le_refl n)).2⟩
  intro i l
  obtain ⟨a,b⟩ := h i (by omega)
  exact ⟨a,(Stage.advance a b (v ⟨i,l⟩)).1⟩

theorem Loaded.high (s : Loaded x) : x 6=true := (s.2 5 (by decide)).symm

theorem Loaded.out (s : Loaded x) : trace x 0 11 13 ∧ Fire (run x 13) := by
  obtain ⟨q,v,h,k⟩ := follow (n:=13) (d:=free) s.1 ⟨45,by decide,s.2⟩ (by decide +kernel)
  have r : ∀v∈(free 13).free,((free 13).val v).testBit 0=true := by decide +kernel
  exact ⟨q,q.2.phase (by decide),(k 0 (by decide)).symm.trans (r _ h)⟩

theorem Loaded.inlet (s : Loaded x) : trace (veto x) 0 11 6 ∧ Ready (midway x) := by
  have a : Lower (veto x) 0 11 := by
    intro i;rw [veto,if_neg (by omega),s.1]
  have b : Has (veto x) 1 9 0x14e := by
    intro i l
    by_cases g : i=5
    · subst i;rw [veto,if_pos (by decide)];rfl
    have r : ∀j : Fin 9,j.val≠5 → (0x14e:Nat).testBit j.val=(0x16e:Nat).testBit j.val :=
      by decide +kernel
    rw [veto,if_neg (by omega),r ⟨i,l⟩ g,s.2 i l]
  have c : Has (veto x) (1+↑(9:Nat)) 1 ((veto x) 10).toNat := by
    intro i l
    rw [show i=0 by omega]
    change ((veto x) 10).toNat.testBit 0=(veto x) 10
    cases veto x 10 <;> rfl
  have d : (front 0).holds (veto x) 0 := by
    have e := b.append c
    cases h : veto x 10
    · rw [h] at e;exact ⟨20,by decide,e⟩
    rw [h] at e;exact ⟨52,by decide,e⟩
  obtain ⟨q,v,h,k⟩ := follow (n:=6) (d:=front) a d (by decide +kernel)
  have u : ∀v∈(front 6).free,agree 9 ((front 6).val v) 0xdb=true := by decide +kernel
  exact ⟨q,q.2,k.replace (by decide) (u _ h)⟩

theorem Ready.returns (s : Ready x) : trace (shield x) 0 17 7 ∧ Loaded (run (shield x) 7) := by
  have a : Lower (shield x) 0 17 := by
    intro i;rw [shield,if_neg (by omega),s.1]
  have b : Has (shield x) 1 11 0xdb := by
    intro i l
    by_cases g : i<9
    · rw [shield,if_neg (by omega),s.2 i g]
    rw [shield,if_pos (by omega)]
    rcases show i=9 ∨ i=10 by omega with rfl|rfl <;> decide
  obtain ⟨q,v,h,k⟩ := follow (n:=7) (d:=back) a ⟨6,by decide,b⟩ (by decide +kernel)
  have u : ∀v∈(back 7).free,agree 9 ((back 7).val v) 0x16e=true := by decide +kernel
  exact ⟨q,q.2.phase (by decide),k.replace (by decide) (u _ h)⟩

theorem Loaded.renew (s : Loaded x) : Loaded (again x) := s.inlet.2.returns.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
