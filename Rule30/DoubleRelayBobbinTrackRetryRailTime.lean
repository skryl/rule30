import Rule30.DoubleRelayBobbinTrackRetryRailOrder

/-! Fixed dyadic clock and post-emission timing. For every command
at or beyond the original length, all the decision rays are already
carrying their actual signals before the observer reaches either.
This has no upper bound on the number of commands. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Sparse (largest)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def base := ((Queue.data p).length+2-3)+5

theorem width : (Q).P=2^base p := by
  change 2*2^((Queue.data p).length+2-3)*2^4=2^(((Queue.data p).length+2-3)+5)
  rw [Nat.pow_add,Nat.mul_comm 2,Nat.mul_assoc]

theorem schedule (k : Nat) : block p k=2^(base p+(largest p+2)*k) := by
  rw [clock,width,Nat.pow_add]

theorem timetable (t : Nat) :
    site p (t+1)=site p t ↔ ∃k,t+1=2^(base p+(largest p+2)*(k+1)) := by
  simp only [holds,schedule]

theorem late {n : Nat} {w : Word} (h : w.length≤n) (c : Channel) :
    Sparse.emission p w n c<block p (D (3*n+1)) := by
  let a := 3*n+3*(n+n*largest p)
  have y : elapsed p w n<(Q).P*(2^a+1) := Sparse.postponed p h (Nat.le_refl _)
  have z : 3*n+2≤D (3*n+1) := (Queue.Diagonal.budget p (3*n+1)).1
  have m := Nat.mul_le_mul_left (largest p+2) z
  have u : a+3≤(largest p+2)*D (3*n+1) := by
    unfold a
    rw [Nat.mul_comm n (largest p)]
    rw [Nat.mul_add (largest p+2),Nat.mul_left_comm (largest p+2) 3,
      Nat.add_mul (largest p) 2] at m
    omega
  have b := Nat.pow_le_pow_right (by decide : 0<2) u
  rw [Nat.pow_add] at b
  have l : due (3*n) c≤2^(3*n)*3 := by cases c <;> simp [due] <;> omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (by unfold a;omega : 3*n≤a)
  have r := Nat.two_pow_pos a
  rw [Sparse.emission,clock]
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right y _)
  rw [←Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

variable {p} {r : Choices} (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "C" => record p X

theorem selected (a : Valid p r) {n : Nat} (h : w.length≤n) :
    nominal p n true (reg p r C n)=elapsed p w n := by
  have v := ready w a n
  cases e : reg p r C n with
  | before f =>
    rw [e] at v
    have y : Sparse.specialize p n f=Sparse.actual p w n := by
      rw [show Sparse.specialize p n=Sparse.specialize p w.length by
        rw [Nat.le_antisymm v.1.1 h]]
      exact v.1.2.1
    simp [nominal,y,Sparse.actual]
  | after s =>
    rw [e] at v
    change s=_ at v
    subst s
    rfl

theorem carried (a : Valid p r) {n : Nat} (h : w.length≤n) (c : Channel) :
    let T := contact p r n (reg p r C n) true c
    let t := Sparse.emission p w n c
    let i := Sparse.site p w n c
    t<T ∧ site p T=i+↑(T-t:Nat) ∧
    C T=run X t i ∧ C T=name (reference Q (3*n)) (tape p w n).head? c := by
  intro T t i
  have l : t<T :=
    Nat.lt_of_lt_of_le (late p h c) (bounds p r a n (reg p r C n) true c).1
  have u : site p T=(Q).tap (index (3*n) c)+↑T :=
    (calendar p (Valid.fits p r a n true c) _).2.2
  have z : C T=name (reference Q (3*n)) (tape p w n).head? c := by
    unfold T contact
    rw [selected w a h]
    exact physical p w (Valid.fits p r a n true) (arrival p w n) c
  refine ⟨l,?_,z.trans (Sparse.generated p w n c).symm,z⟩
  change site p T=(Q).tap (index (3*n) c)+↑t+↑(T-t:Nat)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
