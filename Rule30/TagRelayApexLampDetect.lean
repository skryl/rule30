import Rule30.TagRelayApexLampTrace

/-! The single-column Long detector also works across arbitrary
pin edits. A seven-sample match is necessary on the protected
prefix. The next blank interval rules out every other alignment,
including tests that cross the edit or a turn boundary. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Serial (Edits)
open Retry (block delivered fired flag)
set_option Elab.async false

def test (r : Nat → Row) (dense : Bool) (t : Nat) :=
  ∀j,j<146969 → (dense=true ∨ j≤6 ∨ ∃k,k<372 ∧ j=Beacon.Long.probe k) →
    r (t+j) sensor=Beacon.word j

def blank (r : Nat → Row) (s : Nat) :=
  ∀j,22≤j → j≤422 → r (s+j) sensor=false

theorem ordinary (x : Row) (dense : Bool) (t : Nat) :
    test (run x) dense t ↔ Beacon.Long.test Beacon.Long.count dense x t := Iff.rfl

variable {x : Row} {b dense : Bool} {e : Edits} {s t : Nat} {r : Nat → Row}

theorem gap (g : test r dense t) (l : t<s) (u : s≤t+146940)
    (h : blank r s) : False := by
  obtain ⟨q,a,b,c⟩ := Beacon.Long.cover (m:=372) (s-t) (by omega) (by omega)
  have k := Beacon.Long.high q
  have v := (g _ (by omega) (Or.inr (Or.inr ⟨_,a,rfl⟩))).trans k.2.2
  rw [show t+Beacon.Long.probe q=s+(t+Beacon.Long.probe q-s) by omega,h _ (by omega) (by omega)] at v
  contradiction

theorem shift {u : Nat → Row} (h : ∀j,r (s+j)=u j) (dense : Bool) (t : Nat) :
    test r dense (s+t) ↔ test u dense t := by
  unfold test
  simp only [Nat.add_assoc,h]

theorem window {d L : Nat} {i : Nibble}
    (a : ∀j,j≤d → r (s+j) sensor=Fixed.tone i j)
    (z : blank r (s+L)) (f : 149078≤d+1) (w : L+5≤d+146940)
    (dense : Bool) (l : t<L) :
    test r dense (s+t) ↔ i=5 ∧ t=2109 := by
  constructor
  · intro u
    by_cases v : t+6≤d
    · apply (Fixed.unique i t).mp
      have m (j : Nat) (h : j≤6) : Fixed.tone i (t+j)=Beacon.word j := by
        rw [←a _ (by omega),←Nat.add_assoc]
        exact u _ (by omega) (Or.inr (Or.inl h))
      have y : Fixed.tone i t=Beacon.word 0 := m 0 (by decide)
      rw [Fixed.signature,y,m 1 (by decide),m 2 (by decide),m 3 (by decide),
          m 4 (by decide),m 5 (by decide),m 6 (by decide)]
      decide +kernel
    exact False.elim (gap u (by omega) (by omega) z)
  rintro ⟨rfl,rfl⟩ j k _
  rw [Nat.add_assoc]
  exact a _ (by omega)

theorem silence (g : Prepared x b) (e : Edits) (n : Nat) :
    blank (trace x e) (541959*n) := by
  have z : Beacon.Long.Frame Beacon.Long.count (Serial.frame x e n) 541959 (label (state b e n)) :=
    Beacon.Long.standard (r:=Cross.reader) (n:=43662) (y:=west (table n) (tape (n+1)))
      (powered g e n) (by decide) (by decide) (by decide) (by decide)
  intro j l u
  rw [before _ _ _ _ (by omega)]
  exact z.blank j l u

theorem slot (g : Prepared x b) (e : Edits) (n : Nat) (dense : Bool) (l : t<541959) :
    test (trace x e) dense (541959*n+t) ↔ label (state b e n)=5 ∧ t=2109 := by
  apply window (d:=395119) _ _ (by decide) (by decide) _ l
  · intro j h
    rw [before _ _ _ _ (by omega)]
    exact Beacon.hears (r:=Cross.reader) (n:=43662) (y:=west (table n) (tape (n+1)))
      (powered g e n) (by decide) h
  rw [←Nat.mul_succ]
  exact silence g e _

/-- Zero-indexed retry dates. The opening data block never counts.
These are start ticks. The dense read ends 146968 ticks later. -/
def date (k : Nat) := 541959*(5*k+9)+2109

theorem detects (g : Prepared x b) (e : Edits) (dense : Bool) (t : Nat) :
    test (trace x e) dense t ↔
      ∃k,t=date k ∧ fired b e=true ∧ block (delivered x e) (k+1)=flag := by
  constructor
  · intro u
    let n := t/541959
    have a := slot g e n dense (t:=t%541959) (by omega)
    rw [show 541959*n+t%541959=t by unfold n;omega] at a
    obtain ⟨z,l⟩ := a.mp u
    have p := valid b e n ((unique _).mp z)
    rw [show n=5*(n/5)+4 by omega,authenticate g] at z
    refine ⟨n/5-1,?_,z.2.1,?_⟩
    · unfold date n at *
      omega
    rw [show n/5-1+1=n/5 by omega]
    exact z.2.2
  rintro ⟨k,rfl,a,c⟩
  rw [date,slot g e _ _ (by decide),show 5*k+9=5*(k+1)+4 by omega,authenticate g]
  exact ⟨⟨by omega,a,c⟩,rfl⟩

theorem clear (g : Prepared x b) (l : Retry.Erasures e) (dense : Bool) (t : Nat) :
    test (trace x e) dense t ↔
      ∃k,t=date k ∧ fired b e=true ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [detects g]
  apply exists_congr
  intro k
  have q := Retry.accepts b l (k+1)
  rw [(Retry.frame _ _ _).2.2.1,Retry.hit,decide_eq_true_eq,
      show 5*(k+1)+1=5*k+6 by omega,show 5*(k+1)+2=5*k+7 by omega] at q
  rw [get g,q]
  simp

theorem plain (g : Prepared x b) (dense : Bool) (t : Nat) :
    Beacon.Long.test Beacon.Long.count dense x t ↔ ∃k,t=date k ∧ b=true := by
  have z : Retry.Erasures Serial.quiet := fun _ => by simp [Serial.quiet]
  rw [←ordinary,←show trace x Serial.quiet=run x from funext (raw x),clear g z]
  simp [Retry.fired,Serial.quiet]

end Rule30.TagRelay.Apex.Pin.Lamp
