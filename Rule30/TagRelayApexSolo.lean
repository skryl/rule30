import Rule30.TagRelayApexSoloLane
import Rule30.TagRelayApexBeaconLongWord

/-! One fixed column reads the two consecutive post-fault bits.
The late stock highs restrict a start to a multiple of 101. Every
shifted multiple either hits a guaranteed blank or gives ordinary
status 10. Long probes guard the uncontrolled boundary interval. -/
namespace Rule30.TagRelay.Apex.Solo
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rotor.Front.Pair.Compass (bit)
open Guardian (Mode)
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def early (j : Nat) :=
  j=0 ∨ j=437 ∨ j=851 ∨ j=1265 ∨ j=1680 ∨ j=1900
def late (j : Nat) := j=2283 ∨ j=2288 ∨ j=2289 ∨ j=2292

def probe (m j : Nat) :=
  early j ∨ late j ∨ ∃k,k<m ∧ j=2138+Beacon.Long.probe k

def guards (m : Nat) (v : Nat → Row) (s : Nat) :=
  ∀j,probe m j → v (s+j) site=true

def signal (m : Nat) (v : Nat → Row) (s : Nat) :=
  guards m v s ∧ (v (s+2075) site=false ∨ v (s+2076) site=true)

def classify (m : Nat) (v : Nat → Row) (s : Nat) (b : Mode) :=
  signal m v s ∧
    (if v (s+2076) site then (if v (s+2075) site then Mode.nick else Mode.pass)
     else Mode.blank)=b

structure Frame (v : Nat → Row) (base d : Nat) (i : Nibble) (a : Mode) : Prop where
  start : ∀j,early j → v (base+j) site=true
  blank : ∀j,22≤j → j≤436 → v (base+j) site=false
  stock : ∀j,2282≤j → j≤d → v (base+j) site=background j
  left : v (base+2075) site=false ↔ i=5 ∧ a≠.nick
  right : v (base+2076) site=true ↔ i=5 ∧ a≠.blank

variable {x y : Row} {i : Nibble} {r : Receiver} {a : Mode}
  {v : Nat → Row} {base m n d L t : Nat}

theorem frame (g : Ready x (route r n y) i) (l : 148≤n) (a : Mode)
    (s : ∀j,j≤2161+9*n → v (base+j)=
      if j<2066 then run x j else run (Guardian.clear a (run x 2066)) (j-2066)) :
    Frame v base (2161+9*n) i a := by
  constructor
  · intro j u
    rw [s _ (by unfold early at u;omega),if_pos (by unfold early at u;omega)]
    exact high g l u
  · intro j b c
    rw [s _ (by omega),if_pos (by omega),initial g l (by omega)]
    simp [show ¬j<22 by omega,show j≠437 by omega]
  · intro j b c
    rw [s _ c,if_neg (by omega)]
    exact stock_after g l a b c
  · rw [s _ (by omega),if_neg (by decide)]
    exact Rescue.wire g l a
  rw [s _ (by omega),if_neg (by decide)]
  exact wire g l a

theorem residue (t : Nat) (h : ∀j,late j → background (t+j)=true) : t%101=0 := by
  have e (j : Nat) (b : late j) : background (t%101+j)=true := by
    rw [←h _ b,background,background]
    exact bit.same (by unfold late at b;omega)
  have q : ∀r : Fin 101,background (r.val+2283)=true →
      background (r.val+2288)=true → background (r.val+2289)=true →
      background (r.val+2292)=true → r.val=0 := by decide +kernel
  exact q ⟨t%101,by omega⟩ (e _ (by unfold late;omega)) (e _ (by unfold late;omega))
    (e _ (by unfold late;omega)) (e _ (by unfold late;omega))

private theorem cover (s : Nat) (l : 1≤s) (u : s≤2138+395*m) :
    ∃j,probe m j ∧ s+22≤j ∧ j≤s+436 := by
  by_cases c : 2138<s
  · obtain ⟨k,w,r,q⟩ := Beacon.Long.cover (m:=m) (s-2138) (by omega) (by omega)
    exact ⟨_,Or.inr (Or.inr ⟨_,w,rfl⟩),by omega,by omega⟩
  by_cases p : s≤415
  · exact ⟨437,Or.inl (by unfold early;omega),by omega,by omega⟩
  by_cases p : s≤829
  · exact ⟨851,Or.inl (by unfold early;omega),by omega,by omega⟩
  by_cases p : s≤1243
  · exact ⟨1265,Or.inl (by unfold early;omega),by omega,by omega⟩
  by_cases p : s≤1658
  · exact ⟨1680,Or.inl (by unfold early;omega),by omega,by omega⟩
  by_cases p : s≤1878
  · exact ⟨1900,Or.inl (by unfold early;omega),by omega,by omega⟩
  exact ⟨2283,Or.inr (Or.inl (by unfold late;omega)),by omega,by omega⟩

theorem expected (q : 2138+Beacon.Long.length m≤d+1) (p : 2292≤d)
    (h : Frame v base d i a) : guards m v base := by
  rintro j (b|b|⟨k,l,rfl⟩)
  · exact h.start _ b
  · rw [h.stock _ (by unfold late at b;omega) (by unfold late at b;omega)]
    rcases b with rfl|rfl|rfl|rfl <;> decide +kernel
  have w := Beacon.Long.high k
  rw [h.stock _ (by omega) (by unfold Beacon.Long.length at q;omega)]
  have z := w.2.2
  rw [Beacon.word,Fixed.tone,if_neg (by omega),Fixed.baseline,if_neg (by omega)] at z
  rw [←z,background]
  exact bit.same (by omega)

theorem exactly (q : 2138+Beacon.Long.length m≤d+1) (p : 2292≤d) (c : L+2291≤d+2138+395*m)
    (h : Frame v base d i a) (z : ∀j,22≤j → j≤436 → v (base+L+j) site=false)
    (u : t<L) :
    signal m v (base+t) ↔ t=0 ∧ i=5 := by
  constructor
  · rintro ⟨b,r⟩
    by_cases f : t=0
    · subst t
      rw [Nat.add_zero,h.left,h.right] at r
      exact ⟨rfl,r.elim And.left And.left⟩
    exfalso
    by_cases g : t+2292≤d
    · have w := residue t (by
        intro j l
        have y := b j (Or.inr (Or.inl l))
        rwa [Nat.add_assoc,h.stock _ (by unfold late at l;omega) (by unfold late at l;omega)] at y)
      by_cases k : t≤436
      · have y := b 0 (Or.inl (by unfold early;omega))
        rw [Nat.add_zero,h.blank _ (by omega) k] at y
        contradiction
      have e (j : Nat) (l : 2075≤j) (s : j≤2076) : background (t+j)=background j := by
        rw [background,background]
        exact bit.same (by omega)
      rw [Nat.add_assoc,Nat.add_assoc,h.stock _ (by omega) (by omega),
        h.stock _ (by omega) (by omega),e 2075 (by decide) (by decide),
        e 2076 (by decide) (by decide)] at r
      exact (by decide +kernel : ¬(background 2075=false ∨ background 2076=true)) r
    obtain ⟨j,f,k,l⟩ := cover (m:=m) (L-t) (by omega) (by omega)
    have y := b _ f
    rw [show base+t+j=base+L+(t+j-L) by omega,z _ (by omega) (by omega)] at y
    contradiction
  rintro ⟨rfl,rfl⟩
  refine ⟨expected q p h,?_⟩
  rw [Nat.add_zero,h.left,h.right]
  cases a <;> simp

theorem diagnosis (q : 2138+Beacon.Long.length m≤d+1) (p : 2292≤d)
    (c : L+2291≤d+2138+395*m) (h : Frame v base d i a)
    (z : ∀j,22≤j → j≤436 → v (base+L+j) site=false) (u : t<L) (b : Mode) :
    classify m v (base+t) b ↔ t=0 ∧ i=5 ∧ a=b := by
  rw [classify,exactly q p c h z u]
  have d (s : Bool) : s=true ↔ ¬s=false := by cases s <;> decide
  constructor
  · rintro ⟨⟨rfl,rfl⟩,r⟩
    simp only [Nat.add_zero,d (v (base+2075) site),h.left,h.right] at r
    cases a <;> simp_all
  rintro ⟨rfl,rfl,rfl⟩
  simp only [Nat.add_zero,d (v (base+2075) site),h.left,h.right]
  cases a <;> simp

end Rule30.TagRelay.Apex.Solo
