import Rule30.PentaTollEyeCard

/-! Periodic and arbitrary sequences of alternating ordinary
and open turns. On an open turn the bit used by the update is
the actual value of site 220 at offset 69,193. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.Two.Feedback.Five (State Held packet)
open Rule30.HiddenTile.Holly.Home (period)
open Chart (Pair)
open Routing.Op (Pins LeftEq)
set_option Elab.async false
variable {x : Row} {n : Nat} {a : Rule30.Two.Feedback.Five.State}

abbrev Program := Nat → Card
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => (p n).load (build p (n+1) k)

def supply (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def row (p : Program) (a : Rule30.Two.Feedback.Five.State) : Row := fun j =>
  if j<0 then supply p 0 j else if j<8 then (packet a).testBit j.toNat else false

def Ready (x : Row) (p : Program) (n : Nat) (a : Rule30.Two.Feedback.Five.State) := Held x (supply p n) a

theorem stable (p : Program) (n u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build p n u) (69537*k) (build p n v) := by
  induction k generalizing n u v with
  | zero => intro i g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [build,build,show 69537*(k+1)=69537+69537*k by omega]
        exact Card.same (p n) (ih (n+1) u v (by omega) (by omega))

theorem pins (p : Program) (n k : Nat) :
    Pins (supply p n) (69537*k) (build p n k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable p n ((-j).toNat/69537+1) k (min ((-j).toNat/69537+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem installed (p : Program) (n : Nat) :
    LeftEq (supply p n) ((p n).load (supply p (n+1))) := by
  intro j u
  let k := (-j).toNat/69537
  rw [supply,if_pos u,build]
  exact (Card.same (p n) (pins p (n+1) k) j (by unfold k;omega) u).symm

theorem seed (p : Program) (a : Rule30.Two.Feedback.Five.State) : Ready (row p a) p 0 a := by
  constructor
  · intro j u;rw [row,if_pos u]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

abbrev Values := Nat → Pair
def data (p : Program) (v : Values) (k : Nat) := addr (p k).mode (v k)
def sent (p : Program) (v : Values) (k : Nat) := (p k).dest (v k)
def bit (x : Row) (k : Nat) := run x (period*k+69193) 220
def lamp (x : Row) (k : Nat) := run x (period*k+8) (-1)

def Law (x : Row) (p : Program) (v : Values) := ∀k,
  if (p k).openEye then ∃q,sent p v k=launchState q ∧ data p v (k+1)=state q (bit x k)
  else data p v (k+1)=sent p v k

variable {p : Program} {v : Values}

theorem Ready.installed (h : Ready x p n a) :
    Held x ((p n).load (supply p (n+1))) a :=
  ⟨h.base.trans (Eye.installed p n),h.data⟩

theorem Ready.advance (h : Ready x p 0 (data p v 0)) (g : Law x p v) (k : Nat) :
    Ready (run x (period*k)) p k (data p v k) ∧
    Takes (fixed (run x (depart k))) (supply p (k+1)) (sent p v k) ∧
    Ready (run x (period*(k+1))) p (k+1) (data p v (k+1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have a : Ready (run x (period*k)) p k (data p v k) := by
      cases k with
      | zero => exact h
      | succ k => exact (ih k (by omega)).2.2
    refine ⟨a,?_⟩
    rw [Nat.mul_succ,run_add,depart,run_add]
    have r := g k
    split at r
    next b =>
      obtain ⟨q,d,e⟩ := r
      rw [e,bit,run_add]
      exact Card.openPass (p:=v k) a.installed b d
    next b =>
      rw [r]
      exact Card.shutPass (p:=v k) a.installed (Bool.eq_false_iff.mpr b)

theorem Ready.read (h : Ready x p 0 (data p v 0)) (g : Law x p v) (k : Nat) :
    run x (period*k) (-1)=false ∧ lamp x k=(p k).mode.echo (v k) := by
  rw [lamp,run_add]
  exact Card.tap (p:=v k) (h.advance g k).1.installed

end Rule30.Penta.Toll.Eye
