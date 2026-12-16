import Rule30.DrumPitchCarryTag

/-! A two-slot policy makes an indefinitely recurring high whose selected column alternates with the updated carry. This oscillator travels west. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta
open Rotor.Front.Pulse (eventuallyRepeats)

def alternating (j : Nat) : Bool × Bool := (decide (j%2=1),true)

theorem repeats (j : Nat) : alternating (j+2)=alternating j := by
  rw [alternating,alternating,show (j+2)%2=j%2 by omega]

theorem stock (n : Nat) (q b : Bool) (tail : Row) :
    eventuallyRepeats (row alternating n q b tail) :=
  periodic alternating n q b tail 0 2 (by decide) (fun j _ => repeats j)

theorem active (j : Nat) : state alternating false true j=((alternating j).1,true) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state,ih]
    have a : (alternating (j+1)).1=(!(alternating j).1) := by
      simp only [alternating]
      by_cases h : j%2=1
      · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
      rw [decide_eq_false h,decide_eq_true (by omega)];rfl
    rw [a]
    simp [update,bit,alternating]

theorem pulse (n : Nat) (tail : Row) (j k : Nat) (l : k≤n) :
    let x := row alternating n false true tail
    let r := (alternating j).1
    let m := issue n j k r
    Tern.holds x (due n j) (Tern.phase r) ∧
    Tern.lamp x m=true ∧ Tern.lamp x (issue n j k (!r))=false ∧
    Tern.pin x (due n (j+1))=true ∧
    ∀ d,let u := due n (j+1+d)
        run (Tern.invert x m) (39*u-(39*m+8)) (site u)=false := by
  dsimp only
  have a := restored alternating n false true tail j
  rw [active] at a
  refine ⟨a,?_,?_,?_,extinguished alternating n false true tail j k l (active j)⟩
  · rw [emits _ _ _ _ _ _ _ l,active];simp [bit]
  · rw [emits _ _ _ _ _ _ _ l,active];simp [bit]
  rw [arrival,active]

theorem enabled (n : Nat) (q b : Bool) (tail : Row) (j : Nat) :
    Tern.pin (row alternating n q b tail) (due n (j+1))=(!q && b) := by
  rw [arrival]
  induction j with
  | zero => cases q <;> cases b <;> rfl
  | succ j ih =>
    by_cases e : (!q && b)=true
    · rw [Bool.and_eq_true] at e
      rw [show q=false from (by cases q <;> simp_all),e.2,active];rfl
    rw [state]
    simp only [bit,ih]
    simp [Bool.eq_false_iff.mpr e]

/-- Exact independent support. The carry occupies two coordinated cells. -/
theorem changedSites (p : Policy) (n : Nat) (q b y z : Bool) (tail : Row) (i : Int) :
    row p n q b tail i≠row p n y z tail i ↔
      (i= -1 ∧ b≠z) ∨ ((i=5 ∨ i=7) ∧ q≠y) := by
  have table : ∀q b y z,∀j : Fin 20,
      (feed q b).testBit j.val≠(feed y z).testBit j.val ↔
        (j.val=11 ∧ b≠z) ∨ ((j.val=17 ∨ j.val=19) ∧ q≠y) := by decide +kernel
  rw [row,row,DrumMirror.Rail.shift,DrumMirror.Rail.shift,base,base]
  split
  · simp [show i≠-1 by omega,show i≠5 by omega,show i≠7 by omega]
  split
  · have a := table q b y z ⟨(i- -12).toNat,by omega⟩
    dsimp at a
    rwa [show i= -1 ↔ (i- -12).toNat=11 by omega,
      show i=5 ↔ (i- -12).toNat=17 by omega,
      show i=7 ↔ (i- -12).toNat=19 by omega]
  simp [show i≠-1 by omega,show i≠5 by omega,show i≠7 by omega]

end Rule30.DrumPitch.Carry
