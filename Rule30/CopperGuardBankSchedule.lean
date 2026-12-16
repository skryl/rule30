import Rule30.CopperGuardBankContact

/-!
One contact tick and site and one fixed stationary detector per
table. The receiver distance depends on the table but never on
the supplied address. Both generated reads precede the report.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open CopperGuard.Two (hitAt)
open Watched (alarm)

def limit (t : Word) := period t*age (width t) []
def links (t : Word) := tick t+1+13*limit t
def due (t : Word) := tick t+(72+129*links t)
def station (t w : Word) := port t w-41*↑(links t)
def origin (t : Word) : Int := 31+41*↑(links t)
def start (t w : Word) := Copper.place (seed t w) (station t w)

theorem reserved (t : Word) : tick t<links t := by unfold links;omega

theorem place (t w : Word) : station t w+origin t=port t w+31 := by
  unfold station origin
  omega

variable {t x y : Word} {b : Bool}

theorem timely (e : t=x++false::y) : time t x (stop t y)≤due t := by
  have z : time t x (stop t y)≤limit t := by
    apply Nat.mul_le_mul_left
    change age (stop t y) (current t x (stop t y)).tape-age 0 (input x)≤age (width t) []
    rw [show (current t x (stop t y)).tape=[] from empty e,age,age]
    apply Nat.le_trans (Nat.sub_le ..)
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by decide) (by have := capacity e;unfold stop width;omega)
  unfold due links
  omega

theorem short (e : t=x++false::y) {i : Nat} (a : i≤stop t y) : time t x i≤due t := by
  refine Nat.le_trans ?_ (timely e)
  apply Nat.mul_le_mul_left
  rcases Nat.eq_or_lt_of_le a with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Queue.Binary.earlier (loaded t (input x)) rfl (active e) h)

theorem capture (e : t=x++b::y) : run (start t (input x)) (tick t) (origin t)=b := by
  rw [start,Copper.translate,place,contact e]

theorem firstReport (e : t=x++false::y) :
    Watched.Control.First (start t (input x)) (due t) := by
  have p := (mounted t (input x)).1
  have g := (Copper.announce p (Copper.clean p.1 (reserved t)) (contact e)).1
  exact ⟨(hitAt ..).mpr g.1,fun i h a => g.2 i h ((hitAt ..).mp a)⟩

theorem never (e : t=x++true::y) (i : Nat) : ¬alarm.fires (run (start t (input x)) i) := by
  have p := (mounted t (input x)).1
  intro h
  have g := (hitAt _ _ _).mp h
  by_cases l : i<tick t
  · obtain ⟨_,_,_,a⟩ := Copper.clean p.1 (reserved t)
    exact a i l g
  rw [show i=tick t+(i-tick t) by omega,run_add] at g
  exact (p.block (contact e)).1 _ _ g

theorem broken (e : t=x++b::y) : Failed (run (start t (input x))) 0 ↔ b=false := by
  have p := (mounted t (input x)).1
  rw [start,Copper.centered,station,Copper.inTime p (Copper.clean p.1 (reserved t)),contact e]

end Rule30.Copper.GuardBank
