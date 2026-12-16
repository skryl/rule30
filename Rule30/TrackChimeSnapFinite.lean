import Rule30.TrackChimeSnapResult

/-! One shared finite pulse counter and one delay bit per writer ray.
The local interface uses only activity, expiry, residue and the pulse. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word)
open Divider (Wire)
set_option Elab.async false
set_option maxHeartbeats 400000

def longest : List Word → Nat
  | [] => 0
  | a::v => max a.length (longest v)

theorem bound (xs : List Word) (a : Word) (h : a ∈ xs) : a.length≤longest xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [longest]
    rcases List.mem_cons.mp h with rfl|g
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih g) (Nat.le_max_right _ _)

def width (p : CTS.Program) := longest (List.ofFn p.rules)
def capacity (p : CTS.Program) := 8^width p
theorem nonzero (p : CTS.Program) : 0<capacity p := Nat.pow_pos (by decide : 0<8)

theorem fits (p : CTS.Program) (k : Fin p.size) (b : Option Bool) :
    8^(app p k b).length ∣ capacity p := by
  apply Nat.pow_dvd_pow
  rw [app]
  split
  · exact bound _ _ (List.mem_ofFn.mpr ⟨k,rfl⟩)
  exact Nat.zero_le _

abbrev Register (p : CTS.Program) := Fin (capacity p) × Bool

variable {p : CTS.Program}
def fresh (p : CTS.Program) : Register p := (⟨0,nonzero p⟩,false)

def hit (s : Register p) (a : Fin (modulus p)) (x : Bool) :=
  let v := app p (mode p a) (decode p a)
  x && decide (s.1.val%8^v.length=pack v)

def cycle (s : Register p) (a : Fin (modulus p)) (active expired x : Bool) : Register p :=
  (⟨(s.1.val+x.toNat)%capacity p,Nat.mod_lt _ (nonzero p)⟩,
    if active then expired && hit s a x else s.2)

def outlet (s : Register p) (active expired x : Bool) :=
  (x && !expired) || (active && s.2)

def alarm (a : Fin (modulus p)) (expired x : Bool) :=
  x && expired && (decode p a).isNone

variable (p : CTS.Program) (w : Word) (u : Nat) (f : Wire) (n : Nat)

def frozen : Register p :=
  (Divider.slot f (capacity p) (nonzero p) n,
    Divider.rack (Sieve.stream p w u) (send p w u f) n 0)

theorem reset : frozen p w u f 0=fresh p := by
  apply Prod.ext
  · apply Fin.ext
    simp [frozen,Divider.slot,Divider.tally,fresh]
  rfl

theorem gated (a : Fin (modulus p)) :
    hit (frozen p w u f n) a (f n)=mask (app p (mode p a) (decode p a)) f n := by
  simp only [frozen,hit,mask,Divider.slot,Divider.choose,Nat.mod_mod_of_dvd _ (fits p _ _)]

theorem timed :
    cycle (frozen p w u f n) (label p w n u) (Sieve.lamp p w n u).active
      (Sieve.lamp p w n u).expired (f n)=frozen p w u f (n+1) := by
  apply Prod.ext
  · exact Fin.ext (Divider.localSlot f (capacity p) (nonzero p) n).symm
  simp only [cycle,gated]
  rfl

theorem emitted :
    outlet (frozen p w u f n) (Sieve.lamp p w n u).active
      (Sieve.lamp p w n u).expired (f n)=output p w u f n := rfl

theorem notify :
    alarm (p:=p) (label p w n u) (Sieve.lamp p w n u).expired (f n)=ring p w u f n := rfl

end Rule30.TrackChime.Snap
