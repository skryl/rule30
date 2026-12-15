import Rule30.CompassBellHeadsRead

/-!
The auxiliary row is at a power H. A spare head first walks to
that row. It stays there while the auxiliary head moves through
63 successive matches. The main head moves in its finite cadence.
At the end the auxiliary clock is 64H. Its blank band suffices
to realign the spare precisely with the main.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q live)
open Ring.Peak (level gap)
open Plan (Target)
open Pulse (Word)
open Queue.Half (links)
open Duet (Slot slot top cap width)

variable {p : Target} {s t u v z k : Nat} {x y : Row}

def edge (z k : Nat) := unit k*cap z

theorem nonzero (z k : Nat) : 0<edge z k :=
  Nat.mul_pos (positive k) (Nat.two_pow_pos _)

theorem power (z k : Nat) : gap (edge z k)=edge z k := by
  rw [edge,unit,cap,←Nat.pow_add,Ring.Peak.Color.dyadic]

theorem increase (z k : Nat) : edge z (k+1)=edge z k*64 := by
  rw [edge,stepUnit,edge,Nat.mul_right_comm]

def Dock (e x y : Row) := ∃ t, Walk (reach e) x 0 t ∧ y=q.after x t

theorem docked (a : 0<s) (b : s≤edge z k) :
    Dock (Duet.signal z k) (live s) y ↔ y=Duet.signal z k := by
  have test (v : Nat) :
      Walk (reach (Duet.signal z k)) (live s) 0 v ↔ v=edge z k-s := by
    have h : q.after (live s) (edge z k-s)=Duet.signal z k := by
      rw [Ring.advance,Nat.add_sub_of_le b];rfl
    rw [←h]
    apply firstReach (by omega) (Nat.zero_le _)
    rw [Nat.add_sub_of_le b,power];omega
  simp only [Dock,test,exists_eq_left,Ring.advance,Nat.add_sub_of_le b]
  rfl

def wave (r x : Row) (t u : Nat) := Walk (reach r) x (t+1) u

def measure (r x : Row) (u : Nat) := links (wave r x) 63 0 u

theorem one (a : 0<s) (e : gap s=s) (h : s∣t) :
    wave (live s) (live s) t u ↔ u=t+s := by
  apply walk (by omega)
  intro i m n b
  rw [Ring.advance,reached a,e,←Nat.dvd_add_iff_right (Nat.dvd_refl _)]
  apply iff_congr Iff.rfl
  constructor
  · intro d
    have := Nat.le_of_dvd (by omega : 0<i-t) (Nat.dvd_sub d h)
    omega
  rintro rfl
  exact Nat.dvd_add h (Nat.dvd_refl _)

theorem many (a : 0<s) (e : gap s=s) (h : s∣t) (n : Nat) :
    links (wave (live s) (live s)) n t u ↔ u=t+s*n := by
  induction n generalizing t with
  | zero => rw [links,Nat.mul_zero,Nat.add_zero,eq_comm]
  | succ n ih =>
    rw [links]
    simp only [one a e h,exists_eq_left]
    rw [ih (Nat.dvd_add h (Nat.dvd_refl _)),Nat.mul_succ]
    omega

theorem measured (z k u : Nat) :
    measure (Duet.signal z k) (Duet.signal z k) u ↔ u=edge z k*63 := by
  rw [measure,show Duet.signal z k=live (edge z k) from rfl,many (nonzero z k) (power z k) (Nat.dvd_zero _),Nat.zero_add]

def Align (y f x r : Row) := ∃ t, Walk (matchBand y f) x 0 t ∧ r=q.after x t

theorem aligned (b : s≤u) (c : u-s<v) (g : gap v=v) :
    Align (live u) (live v) (live s) y ↔ y=live u := by
  have test (t : Nat) : Walk (matchBand (live u) (live v)) (live s) 0 t ↔ t=u-s := by
    apply walk (Nat.zero_le _)
    intro i _ hi l
    rw [Ring.advance,matched (by omega) (by omega),g]
    apply iff_congr Iff.rfl
    constructor
    · intro d
      by_cases eq : i=u-s
      · exact eq
      have := Nat.le_of_dvd (by omega : 0<u-(s+i)) d
      omega
    rintro rfl
    rw [Nat.add_sub_of_le b,Nat.sub_self]
    exact Nat.dvd_zero _
  simp only [Align,test,exists_eq_left,Ring.advance,Nat.add_sub_of_le b]

theorem bound (p : Target) (z j : Nat) (w : Word) :
    launch p z j w+unit j≤edge z (j+w.length) := by
  induction w generalizing j with
  | nil =>
    rw [List.length_nil,Nat.add_zero,launch,body,edge,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Duet.limit z)
  | cons b w ih =>
    have e := endpoint p z j b w
    have g := ih (j+1)
    rw [List.length_cons,show j+(w.length+1)=j+1+w.length by omega]
    rw [stepUnit] at g
    omega

theorem pace (a : Slot p) (z : Nat) (fresh b : Bool) :
    64*cap z≤a.speed z fresh b := by
  have h := Duet.tall z
  have e : cap z≤top z*2 := by
    rw [cap,Duet.height,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have v : charge a.odd a.mark b≤25 := by
    cases a.odd <;> cases a.mark <;> cases b <;> decide
  rw [Duet.Slot.speed]
  split <;> omega

theorem rates (p : Target) (z k : Nat) (a : 0<k) (fresh b : Bool) :
    edge z k≤gain p z k fresh [b] ∧ gain p z k fresh [b]<edge z k*63 := by
  have r := pace (slot p k) z fresh b
  have v := (Duet.ratio (slot p k) z fresh b).2
  rw [Duet.speed _ _ _ a,edge,Duet.period _ _ a,Duet.scale k a,Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ r,Nat.mul_lt_mul_of_pos_left v (positive _)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
