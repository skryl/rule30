import Rule30.CopperAnthemVeto

/-! The common plate contact fits strictly inside all four actual command intervals. The shortest interval is just three age units wide before scaling. -/
namespace Rule30.Copper.Anthem
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

def coefficient (x y : Bool) (j : Nat) :=
  2^j*(2*body (iterateSource CTS.next (target x y) j).tape+5)
private theorem values : ∀x y : Bool,
    (nand x y=true → coefficient x y 0=517 ∧ coefficient x y 1=2129926 ∧
      coefficient x y 14=2179072 ∧ coefficient x y 15=539066368) ∧
    (nand x y=false → coefficient x y 0=131591 ∧ coefficient x y 1=131594 ∧
      coefficient x y 2=139603214860) := by decide +kernel

variable (h n : Nat)
def scale := (rig h n).period*unit h n
theorem ample : 0<scale h n :=
  Nat.mul_pos (Unison.bright _) (Nat.mul_pos (positive h n) (Nat.two_pow_pos _))

theorem schedule :
    scale h n*131591≤(rig h n).tick ∧ (rig h n).tick<scale h n*131593 := by
  have b := Nat.mul_le_mul_right (2^K h n) (large h n)
  change 3*2^K h n≤unit h n at b
  obtain ⟨a,d⟩ := limits h n
  have e : delay h n<unit h n*131593 := by
    unfold reserve at *
    omega
  rw [Socket.tick,duration,scale,Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ a,Nat.mul_lt_mul_of_pos_left e (Unison.bright _)⟩

variable (x y : Bool)

theorem strobe (j : Nat) :
    (rig h n).strobe (tape h x y) (K h n+j)=
      2^K h n*coefficient x y j-age 0 (tape h x y) := by
  change age (K h n+j) (iterateSource CTS.next (root h x y) (K h n+j)).tape-_=_
  rw [plus _ (K h n),show iterateSource CTS.next (root h x y) (K h n)=
    target x y from arrived h n x y,age,Nat.pow_add,Nat.mul_assoc]
  rfl

theorem bracket (j : Nat) :
    scale h n*(coefficient x y j-1)≤launch h n x y (K h n+j) ∧
      launch h n x y (K h n+j)<scale h n*coefficient x y j := by
  have c : 0<coefficient x y j := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have a : 0<age 0 (tape h x y) := by simp [age]
  rw [launch,Quartet.time,strobe,scale,unit,←Nat.mul_assoc,Nat.mul_assoc _ (2^K h n),
    Nat.mul_assoc _ (2^K h n),Nat.mul_sub _ (coefficient x y j),Nat.mul_one]
  exact ⟨Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (short h n x y) _),
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.mul_pos (Nat.two_pow_pos _) c) a)
      (Nat.mul_pos (Unison.bright _) (positive h n))⟩

theorem inside :
    let t := launch h n x y
    t (K h n)<(rig h n).tick ∧ (rig h n).tick<t (K h n+1) := by
  have a := (bracket h n x y 0).2
  have b := (bracket h n x y 1).1
  have s := schedule h n
  have l := ample h n
  rw [Nat.add_zero] at a
  dsimp only
  cases e : nand x y
  · obtain ⟨u,v,_⟩ := (values x y).2 e
    rw [u] at a;rw [v] at b;omega
  obtain ⟨u,v,_⟩ := (values x y).1 e
  rw [u] at a;rw [v] at b;omega

theorem ringing (e : nand x y=true) :
    let t := launch h n x y
    let d := Chant.due (rig h n)
    t (K h n+14)<d ∧ d<t (K h n+15) := by
  have a := (bracket h n x y 14).2
  have b := (bracket h n x y 15).1
  have s := schedule h n
  have l := ample h n
  obtain ⟨_,_,u,v⟩ := (values x y).1 e
  rw [u] at a;rw [v] at b
  dsimp only [Chant.due,Chant.links]
  omega

theorem listening (e : nand x y=false) :
    let t := launch h n x y
    let d := Chant.due (rig h n)
    t (K h n+1)<d ∧ d<t (K h n+2) := by
  have a := (bracket h n x y 1).2
  have b := (bracket h n x y 2).1
  have s := schedule h n
  have l := ample h n
  obtain ⟨_,u,v⟩ := (values x y).2 e
  rw [u] at a;rw [v] at b
  dsimp only [Chant.due,Chant.links]
  omega

end Rule30.Copper.Anthem
