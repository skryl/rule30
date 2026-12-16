import Rule30.CopperGuardStampTrit

/-! Locate the westernmost stamp in an eleven-tick block.
No restriction is imposed on data east of the true stamp. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

variable {x : Row} {a i : Int} {t d u n : Nat} {s z : Trace}

def sees (s : Trace) (d u : Nat) :=
  ∀j : Fin 10,cell s (d+j.val) u=glyph j.val

def Fix (s : Trace) (n d u : Nat) :=
  d≤n ∧ u≤10 ∧ sees s d u ∧
    ∀e : Fin (n+1), ∀v : Fin 11, sees s e.val v.val → e.val≤d

instance (s : Trace) (d u : Nat) : Decidable (sees s d u) := by unfold sees; infer_instance
instance (s : Trace) (n d u : Nat) : Decidable (Fix s n d u) := by unfold Fix; infer_instance

theorem visible (h : Ready x a) (e : Until x a t) (b : u≤10) (w : i-↑d≤a) :
    sees (record (run x) i t) d u ↔ i-↑d=a ∧ u=delay t := by
  rw [←mark h e b w,sees,Stamp]
  apply forall_congr'
  intro j
  rw [decode (orbit x i),show i-↑(d+j.val)=i-↑d-↑j.val by omega]

theorem locate (h : Ready x a) (e : Until x a t) (b : a≤i) (w : i≤a+↑n) :
    Fix (record (run x) i t) n d u ↔ i-↑d=a ∧ u=delay t := by
  constructor
  · rintro ⟨_,l,g,f⟩
    have r := (bound t).1
    have q := f ⟨(i-a).toNat,by omega⟩ ⟨delay t,by omega⟩
      ((visible (d:=(i-a).toNat) h e r (by omega)).mpr ⟨by omega,rfl⟩)
    dsimp at q
    exact (visible h e l (by omega)).mp g
  rintro ⟨q,rfl⟩
  refine ⟨by omega,(bound t).1,(visible h e (bound t).1 (by omega)).mpr ⟨q,rfl⟩,?_⟩
  intro k v g
  by_cases l : i-↑k.val≤a
  · have := ((visible h e (u:=v.val) (by omega) l).mp g).1
    omega
  omega

theorem coincide (e : Same s z (n+19)) (b : d≤n) (l : u≤10) :
    sees s d u ↔ sees z d u := by
  unfold sees
  apply forall_congr'
  intro j
  rw [copy e (d:=d+j.val) (u:=u) (by omega)]

theorem retain (e : Same s z (n+19)) : Fix s n d u ↔ Fix z n d u := by
  unfold Fix
  by_cases b : d≤n
  · by_cases l : u≤10
    · have f : ∀j : Fin (n+1), ∀v : Fin 11,sees s j.val v.val ↔ sees z j.val v.val :=
        fun j v => coincide e (by omega) (by omega)
      simp only [coincide e b l,f]
    simp [l]
  simp [b]

end Rule30.Copper.GuardStamp
