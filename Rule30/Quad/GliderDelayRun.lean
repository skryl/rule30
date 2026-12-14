import Rule30.Quad.GliderDelayTail

/-!
One input row can support all levels simultaneously when the left
period may depend on n and k. An exact alarm is a contact during
the scan launched at the first marker. The fixed-blank version in
GliderDelayProgram gives a finite choice of levels instead.
-/
namespace Rule30.Quad.Glider.Delay
open Ruler
open HeadContact (Reaches Stops probe write)

def orbit (w : List Bool) (k i r : Nat) :=
  frame (start w (stock w.length k)) (elapsed w+period w.length i*r)

variable {k i : Nat} {w : List Bool}

theorem shared (w : List Bool) (k i r B : Nat) :
    visit w k B false (stock w.length k) i r=orbit w k i r := by
  rw [atLaunch,equivalent]
  rfl

theorem matched (ok : count w=k) : arrive w (stock w.length k)=base w := by
  funext j
  by_cases a : j≥0
  · exact (baseHigh w _ _ a).symm
  let B := (-j).toNat
  rw [←equivalent w.length k B,base,Courier.paste,if_pos (by omega)]
  have h := load ok B (cell B false) (stock w.length k) j (by unfold B;omega) (by omega)
  simpa only [config,cell,ite_self,Hidden.blank] using h

/-- The guard is repeated on one unbounded orbit, with no maximum
level in the initial preparation. -/
theorem guard (small : k≤w.length) (low : 92*w.length≤i) (r : Nat) :
    Reaches (orbit w k i r) 0 (depth w i) ↔ count w=k := by
  rw [←shared _ _ _ _ (reserve w.length i)]
  exact access small low (Nat.le_refl _) _ _ _

theorem running (ok : count w=k) (i r : Nat) :
    Reaches (orbit w k i r) 0 (depth w i) ∧
    probe (orbit w k i r) 0 (depth w i)=decide (r%2=1) ∧
    write (orbit w k i r) 0 (depth w i)=(!decide (r%2=1)) ∧
    probe (orbit w k i (r+1)) 0 (depth w i)=write (orbit w k i r) 0 (depth w i) ∧
    ∀ j> -(depth w i:Int),orbit w k i r j=arrive w (stock w.length k) j := by
  have a := levels ok (Nat.le_refl i) false (stock w.length k) r
  rw [←shared _ _ _ _ (reserve w.length i),←shared _ _ _ (r+1) (reserve w.length i)]
  refine ⟨a.reach,a.read,a.written,a.reused,?_⟩
  have h := a.restored
  unfold launch at h
  rw [equivalent] at h
  simpa only [visit,launch,equivalent] using h

/-- A hit supplies an exact clock at arbitrary precision. -/
theorem decode (ok : count w=k) (r p : Nat) :
    (controller w).count (orbit w k 0 r) p=r%2^p := by
  rw [orbit,add,show frame (start w (stock w.length k)) (elapsed w)=base w from matched ok]
  exact (controller w).decode _ _

theorem alarm (small : k≤w.length) :
    (∃ d, 0<d ∧ Stops (arrive w (stock w.length k)) 0 d) ↔ count w≠k := by
  constructor
  · rintro ⟨d,pos,h⟩ ok
    rw [matched ok] at h
    have a : base w 0=true := (controller w).start.1
    have z := ((HeadContact.stops_iff a pos).1 h).2
    rw [base,Courier.paste,if_pos (by omega)] at z
    contradiction
  intro ne
  obtain ⟨i,m,gap,hi⟩ := discrepancy small ne
  have a := (miss gap (B:=92*w.length) hi false (stock w.length k) (92*w.length) 0
    (by omega)).1
  rw [visit,Nat.mul_zero,origin,launch,equivalent] at a
  exact ⟨address i,positive i,a⟩

end Rule30.Quad.Glider.Delay
