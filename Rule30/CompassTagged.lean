import Rule30.CompassTable
import Rule30.CompassLabel

/-!
One detector for all sixteen operations. A final inversion labels
the sample that computes the designated answer. Initial writes
cannot report. The row is never edited.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write

def reserved (_ : Nat) := invert
def gate := label reserved 1
def send (a b : Bool) : Program
  | 0 => set a
  | 1 => set b
  | 2 => sample
  | _ => invert

def gateRow (f : Bool → Bool → Bool) (a b : Bool) :=
  short (send a b) 4 (seedOf (code f))

theorem select (a b : Bool) (i : Nat) (lt : i+1<4) :
    Matches (send a b) (i+1) reserved 0 1 ↔ i=2 := by
  constructor
  · intro h
    have e := h 0 (by decide)
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · change set b=invert at e
      simp [set,sample,invert] at e
    · change sample=invert at e
      simp [set,sample,invert] at e
    rfl
  rintro rfl j hj
  rw [show j=0 by omega]
  rfl

theorem selected (f : Bool → Bool → Bool) (a b : Bool) :
    answer (send a b) (startWord (seedOf (code f))) 2=f a b := by
  rw [←code_eq f a b,←table]
  rfl

theorem seen (f : Bool → Bool → Bool) (a b : Bool) (t : Nat) :
    gate.fires (run (gateRow f a b) t) ↔ t=6221 ∧ f a b=true := by
  rw [gate,gateRow,labeled]
  constructor
  · rintro ⟨i,lt,rfl,h,e⟩
    rw [(select a b i lt).mp e,selected] at h
    rw [(select a b i lt).mp e]
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨2,by decide,rfl,(selected f a b).trans h,(select a b 2 (by decide)).mpr rfl⟩

theorem only (f : Bool → Bool → Bool) (a b : Bool) :
    gate.eventually (gateRow f a b) ↔ f a b=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((seen f a b t).mp h).2
  intro h
  exact ⟨6221,(seen f a b 6221).mpr ⟨rfl,h⟩⟩

theorem path (f : Bool → Bool → Bool) (a b : Bool) :
    let x := gateRow f a b
    run x 953 296=a ∧ run x 3587 296=b ∧ run x 6221 296=f a b ∧
    run x 7059 150=(!f a b) := by
  have h := (short_active (send a b) (seedOf (code f)) (by decide : 2<4)).observe
  dsimp only at h
  rw [selected] at h
  exact ⟨(short_active _ _ (by decide : 0<4)).observe.2.2.2.2.2.1,
    (short_active _ _ (by decide : 1<4)).observe.2.2.2.2.2.1,h.2.2.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
