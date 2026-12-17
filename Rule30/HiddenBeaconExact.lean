import Rule30.HiddenBeaconStore

/-! Among all 442 ways to place one isolated flip on the field, exactly
four remain silent. The word detector for a pair of flips has no exceptions. -/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def field (s : Int) (p k : Nat) : Row := fun i => lane false p (i-s+k)
def label (a : Bool) (j : Int) := if j=0 then a else false
def flip (s : Int) (x : Row) : Row := fun i => x i ^^ decide (i=s)

theorem location (s : Int) (i : Int) (b : Bool) :
    (slot b+1+((i-s+25)%26).toNat)%26 = ((i-s+↑(slot b))%26).toNat := by
  omega

theorem empty (b : Bool) (s : Int) (r : Nat) :
    store b s (label false) r = field s (phase b r) (slot b) := by
  funext i
  simp [store,cell,label,field,lane,location s i b]

theorem special : ∀ r : Fin 3, 1 ≤ r.val → ∀ i : Fin 26,
    ((clock true r.val).testBit i.val ^^ (clock false r.val).testBit i.val) =
      decide (i.val=25) := by
  decide +kernel

theorem written (b : Bool) (s : Int) {r : Nat} (hr : r=1 ∨ r=2) :
    store b s (label true) r = flip s (field s (phase b r) (slot b)) := by
  funext i
  rw [store,cell,location,flip,field,lane]
  by_cases h : (i-s+25)/26=0
  · rw [label,if_pos h]
    have w := special ⟨r,by omega⟩ (by dsimp;omega) ⟨((i-s+25)%26).toNat,by omega⟩
    dsimp only at w
    simp only [w,show (((i-s+25)%26).toNat=25)=(i=s) by apply propext;omega]
  · simp [label,h,show i≠s by omega]

theorem flip_one (s : Int) (p k : Nat) : Pulse (flip s (field s p k)) s p k 1 := by
  intro i _
  by_cases h : i=s
  · subst i; simp [flip,field]
  by_cases l : i<s
  · simp [flip,field,h,l]
  have f : (1:Nat).testBit (i-s).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
  simp [flip,field,h,l,f]

theorem masked (s : Int) {p k : Nat} (h : Hidden p k) (t : Nat) :
    ¬Alarm (run (flip s (field s p k)) t) := by
  rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  · exact written false s (r:=1) (Or.inl rfl) ▸ silent false s (label true) 1 t
  · exact written false s (r:=2) (Or.inr rfl) ▸ silent false s (label true) 2 t
  · exact written true s (r:=1) (Or.inl rfl) ▸ silent true s (label true) 1 t
  · exact written true s (r:=2) (Or.inr rfl) ▸ silent true s (label true) 2 t

theorem exactly {s : Int} {p k : Nat} (hp : p<17) (hk : k<26) (pos : 53≤s) :
    (∃ t, Alarm (run (flip s (field s p k)) t)) ↔ ¬Hidden p k := by
  constructor
  · rintro ⟨t,h⟩ w
    exact masked s w t h
  · intro e
    obtain ⟨t,h,_⟩ := receives (flip_one s p k) hp hk pos (Or.inr ⟨rfl,e⟩)
    exact ⟨t,h⟩

end Rule30.HiddenBeacon
