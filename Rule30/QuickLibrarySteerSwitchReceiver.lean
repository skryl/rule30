import Rule30.QuickLibrarySteerSwitchRun

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! A fixed exterior encoding and the first decoded symbol.
The station is untouched throughout the programmed part of the run. -/

def home (n : Nat) : Int := 137+3562*↑n
def endAt (n : Nat) : Int := home n-30*↑n
def install (v : List Op) (s : Bool) : Row := fun i =>
  let j := home v.length
  if i<j then deck j v i else (Duet.bits s).testBit (i-j).toNat

def due (n : Nat) (s : Bool) := 81*n+flight s (endAt n)

variable {x : Row} {j : Int} {s b : Bool} {v : List Op}

theorem ready (v : List Op) (s : Bool) : Ready (install v s) (home v.length) v s := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i _
  simp only [install,if_neg (show ¬home v.length+↑i<home v.length by omega)]
  rw [show (home v.length+↑i-home v.length).toNat=i by omega]

theorem Ready.shield (h : Ready x j v s) (r : 81*↑v.length<j-3432*↑v.length)
    (t : Nat) (l : t<81*v.length) : Duet.read (run x t)=none := by
  have g (i : Int) (e : i≤0) : run x t i=run (wall j) t i := by
    apply light_cone
    intro k _ u
    rw [h.west _ (by omega),Switch.west _ _ _ (by omega)]
  rw [Duet.read,if_pos]
  rw [g _ (by omega),g _ (by omega),run_wall]
  unfold wall base;congr 2;omega

theorem Ready.report (h : Ready x j v s) (p : 81*↑v.length<j-3432*↑v.length)
    (r : 5≤j-30*↑v.length) :
    First x (eval v s) (81*v.length+flight (eval v s) (j-30*↑v.length)) := by
  have e := h.output.arrives (by
    have : Duet.lower (eval v s)≤5 := by cases eval v s <;> decide
    omega)
  refine ⟨by rw [run_add];exact e.1,?_⟩
  intro t u
  by_cases l : t<81*v.length
  · exact h.shield p t l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 81*v.length≤t)
  rw [run_add]
  exact e.2 k (by omega)

theorem first (v : List Op) (s : Bool) :
    First (install v s) (eval v s) (due v.length (eval v s)) :=
  (ready v s).report (by unfold home;omega) (by unfold home;omega)

theorem answer (v : List Op) (s b : Bool) :
    (∃t,First (install v s) b t) ↔ b=eval v s := by
  constructor
  · rintro ⟨t,g⟩
    exact (g.unique (first v s)).1
  rintro rfl
  exact ⟨_,first v s⟩

theorem left (v : List Op) (s : Bool) (i : Int) (l : i≤0) :
    install v s i=base i := by
  rw [(ready v s).west _ (by unfold home;omega),west _ _ _ (by unfold home;omega)]
  unfold wall base home;congr 2;omega

theorem blank (v : List Op) (s : Bool) (i : Int) (l : home v.length+11≤i) :
    install v s i=false := by
  rw [install]
  rw [if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases s <;> decide :
    Duet.bits s<2^11) (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Quick.Seven.Library.Steer.Switch
