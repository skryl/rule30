import Rule30.CompassBellShoreFlight

/-!
For any legal launch, the actual head wire at a marked slot
inhibits the normal pulse reaching site two. On ordinary slots
the wire cannot change the reported bit at the appointed crossing.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Plan (Target)
open Pulse (Word)
open Ruler (frame)

structure Entry where
  table : Target
  payload : Nat
  slot : Nat
  tape : Word

namespace Entry

def stamp (a : Entry) := Port.launch a.table a.payload a.slot a.tape
def hot (a : Entry) := Bridge.marked a.table a.slot a.tape
def head (a : Entry) := a.tape.head?.getD false
def pin (a : Entry) : Int := ↑(port a.stamp)
def receipt (a : Entry) := due a.stamp

variable (a : Entry)

theorem positive : 0<a.stamp :=
  Nat.mul_pos (Bell.positive a.slot) (Nat.succ_pos _)

theorem active : 13 ∣ a.stamp ↔ a.hot :=
  Bridge.odd_part a.table a.payload a.slot a.tape

private theorem status :
    legal a.stamp ∧ (a.head=true ↔ a.stamp%13=0 ∨ a.stamp%13=11) := by
  have r : (a.stamp+3)%13=label (armed a.table a.slot) a.tape.head? :=
    Port.residue a.table a.payload a.slot a.tape
  unfold legal head
  cases h : a.tape.head? with
  | none =>
    rw [h,label] at r
    simp
    omega
  | some b =>
    rw [h] at r
    cases b <;> cases v : armed a.table a.slot <;> rw [v,label] at r <;>
      simp at r ⊢ <;> omega

theorem allowed : legal a.stamp := a.status.1

theorem literal : a.head=true ↔ a.stamp%13=0 ∨ a.stamp%13=11 :=
  a.status.2

theorem baseline : wall a.pin=true ↔ a.stamp%13=11 := by
  have w := at_port a.stamp 0
  rw [Int.add_zero] at w
  rw [pin,w]
  rcases a.allowed with e|e|e|e|e <;> rw [e] <;> decide +kernel

theorem changes : a.head≠wall a.pin ↔ a.hot := by
  rw [←a.active,Nat.dvd_iff_mod_eq_zero]
  have l := a.literal
  have b := a.baseline
  cases u : a.head <;> cases v : wall a.pin <;> rw [u] at l <;>
    rw [v] at b <;> simp at l b ⊢ <;> omega

theorem same_head {b : Entry} (h : a.pin=b.pin) : a.head=b.head := by
  have e : a.stamp=b.stamp := by
    unfold pin port age at h
    omega
  exact Bool.eq_iff_iff.mpr (by rw [a.literal,b.literal,e])

theorem transmitted {x : Row} (h : Ready x a.stamp) :
    frame x (age a.stamp+1) 226=run x a.receipt 2 ∧
    (run x a.receipt 2=true ↔ a.hot ∧ x a.pin=false) ∧
    (alarm x a.receipt=true ↔ a.hot ∧ x a.pin=true) := by
  refine ⟨h.gate a.allowed a.positive,?_⟩
  rw [receipt,h.received a.allowed,h.flash a.allowed,←a.active,pin,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem checked {x : Row} (h : Ready x a.stamp) (b : x a.pin=a.head) :
    alarm x a.receipt=true ↔ a.hot := by
  rw [(a.transmitted h).2.2,b,←a.active,Nat.dvd_iff_mod_eq_zero,a.literal]
  omega

theorem first {x : Row} (h : Ready x a.stamp) (b : x a.pin=a.head) (v : a.hot) :
    alarm x a.receipt=true ∧ ∀ t<a.receipt, alarm x t=false :=
  ⟨(a.checked h b).mpr v,fun _ lo => h.silent lo⟩

end Entry
end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
