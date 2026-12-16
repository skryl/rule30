import Rule30.FlareInverterChainFlip

/-! Take the entire west from one reference installation and vary
only the source suffix. All eastern rays survive every substitution.
Before contact the site-2 clock is identical on every input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
open DoubleRelay.Bobbin.Track
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n d k : Nat}

def start (t d : Nat) := place t d-↑t

def install (x y : Row) (t : Nat) (i : Int) (d : Nat) : Row := fun j =>
  if j<start t d then plate x t i d j else y (j-shift t i d)

theorem reference (x : Row) (t : Nat) (i : Int) (d : Nat) :
    install x x t i d=plate x t i d := by
  funext j
  rw [install]
  split
  · rfl
  have g := original x t i d 0 (j-shift t i d) (by unfold shift;unfold start at *;omega)
  rw [Int.sub_add_cancel,run,run] at g
  exact g.symm

theorem common (x y z : Row) (t : Nat) (i : Int) (d : Nat) (e : j<start t d) :
    install x y t i d j=install x z t i d j := by
  rw [install,install,if_pos e,if_pos e]

theorem retained (x y : Row) (t : Nat) (i : Int) (d u : Nat) (j : Int) (l : i-↑t≤j-↑u) :
    run (install x y t i d) u (j+shift t i d)=run y u j := by
  rw [←original y t i d u j l,←reference y t i d]
  apply light_cone
  intro p a b
  rw [install,install,if_neg (by unfold start;unfold shift at a;omega),
    if_neg (by unfold start;unfold shift at a;omega)]

theorem actual (x y : Row) (t : Nat) (i : Int) (d : Nat) :
    run (install x y t i d) t (place t d)=run y t i := by
  have h := retained x y t i d t i (by omega)
  rwa [show i+shift t i d=place t d by unfold shift;omega] at h

theorem commonRun (x y : Row) (t : Nat) (i : Int) (d u : Nat)
    (h : j+↑u<start t d) :
    run (install x y t i d) u j=run (plate x t i d) u j := by
  apply light_cone
  intro p a b
  rw [install,if_pos (by omega)]

theorem quietBefore (x y : Row) (t : Nat) (i : Int) (d : Nat) (e : u≤t+d) :
    Base (run (install x y t i d) u) 13 (51+39*↑u) := by
  intro p a
  rw [commonRun _ _ _ _ _ _ (by unfold start place Pin.place;omega),plate]
  exact (Pin.ready (t+d)).exterior (Pin.cover ..) e _ a

theorem armed (x y : Row) (t : Nat) (i : Int) (d : Nat) :
    Armed (install x y t i d) (site 0) := by
  have z : Base (install x y t i d) 13 51 := quietBefore x y t i d (Nat.zero_le _)
  rw [show site 0=9 by decide]
  refine ⟨fun i l => ?_,?_⟩
  · rw [z i (by omega),show 47+(i-9)=51+(i-13) by omega]
  rw [wrd,wrd,wrd,wrd,wrd,z _ (by decide),z _ (by decide),z _ (by decide),z _ (by decide)]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter.Chain
