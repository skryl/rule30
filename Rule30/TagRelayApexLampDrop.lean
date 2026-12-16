import Rule30.TagRelayApexLampCut

/-! Erase an actual transmitted high at the receiver. There is only
one changed site, followed by ordinary Rule 30 forever. The exact
set of alarm windows loses the selected copy and no other copy. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Live
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Retry (miss high)
open Recurrent (toggle)
set_option Elab.async false

def erasedAt (n : Nat) := 662650+Retry.tick (high n)
def dropped (x : Row) (n : Nat) := toggle (run x (erasedAt n)) 42512

variable {x : Row} {i : Nibble}

theorem time (n : Nat) : erasedAt n=4354435+2709795*n := by
  unfold erasedAt Retry.tick Retry.high
  omega

theorem miss_erasures (n : Nat) : Retry.Erasures (miss n) := by
  intro j
  unfold Retry.miss
  split <;> simp

theorem miss_opening (n : Nat) : miss n 0=none :=
  if_neg (by unfold Retry.high;omega)

theorem real (g : Ready x west i) (h : Retry.Live.Halts i) (n : Nat) :
    run x (erasedAt n) 42512=true ∧ dropped x n 42512=false ∧
    ∀j,dropped x n j≠run x (erasedAt n) j ↔ j=42512 := by
  have p := (train_at g Serial.quiet n).mpr ⟨h,rfl⟩
  rw [Retry.raw,Retry.block,Retry.flag,Prod.mk.injEq,Prod.mk.injEq] at p
  have a : run x (erasedAt n) 42512=true := by
    rw [erasedAt,run_add]
    exact p.2.1
  exact ⟨a,by rw [dropped,toggle,if_pos rfl,a];rfl,fun j => Recurrent.toggle_one _ _ _⟩

theorem unchanged (x : Row) (n t : Nat) (a : t<erasedAt n) :
    runWith x (miss n) t=run x t := by
  by_cases l : t<662650
  · rw [runWith,if_pos l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [later,run_add]
  rw [erasedAt] at a
  change trace (source x) (miss n) j=run (source x) j
  clear l
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,←ih (by omega)]
    funext k
    apply Classical.byContradiction
    intro v
    obtain ⟨r,p,_,q⟩ := (transition _ _ _ _).mp v
    rw [Retry.miss,if_neg (by intro z;rw [z] at p;omega)] at q
    contradiction

theorem at_loss (g : Ready x west i) (h : Retry.Live.Halts i) (n : Nat) :
    trace (source x) (miss n) (Retry.tick (high n))=dropped x n := by
  rw [←Nat.add_zero (Retry.tick (high n)),suffix _ _ _ _ (by decide),run,
      Retry.earlier _ _ _ (Nat.le_refl _),show miss n (high n)=some false from if_pos rfl,
      Serial.applyAt,Option.getD_some,write,←run_add,source,←run_add]
  funext j
  rw [replace,dropped,toggle]
  by_cases p : j=42512
  · subst j
    rw [if_pos rfl,if_pos rfl,(real g h n).1]
    rfl
  rw [if_neg p,if_neg p]
  rfl

theorem after (g : Ready x west i) (h : Retry.Live.Halts i) (n t : Nat) :
    runWith x (miss n) (erasedAt n+t)=run (dropped x n) t := by
  rw [erasedAt,Nat.add_assoc,later, Lamp.later _ _ _ _ t,at_loss g h]
  intro j a
  exact if_neg (by intro z;rw [z] at a;omega)

theorem one_loss (g : Ready x west i) (h : Retry.Live.Halts i) (n : Nat)
    (dense : Bool) (t : Nat) :
    test (runWith x (miss n)) dense t ↔ ∃k,t=showAt k ∧ k≠n := by
  rw [accepted g (miss_erasures n),miss_opening]
  simp only [h,true_and]
  apply exists_congr
  intro k
  unfold Retry.miss Retry.high
  split <;> split <;> simp <;> omega

/-- The remaining orbit rejects the corrupted copy. It starts an
alarm exactly 3897750 ticks after the edit, then every 2709795. -/
theorem recovered (g : Ready x west i) (h : Retry.Live.Halts i) (n : Nat)
    (dense : Bool) (t : Nat) :
    Beacon.Long.test Beacon.Long.count dense (dropped x n) t ↔ ∃k,t=3897750+2709795*k := by
  rw [←Lamp.ordinary,←shift (after g h n),one_loss g h]
  constructor
  · rintro ⟨k,a,l⟩
    rw [time,formula] at a
    exact ⟨k-n-1,by omega⟩
  rintro ⟨k,rfl⟩
  exact ⟨n+1+k,by rw [time,formula];omega,by omega⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Live
