import Rule30.DoubleRelayBobbinTrackRetryRailTap

/-! Direct physical head decisions. Until the original input
runs out, reserve two candidate phases per ray. Both are known
before entering the block. Thereafter use only one phase per ray.
The direction, speed and clock of the observer never change. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Sparse (State Credit specialize)
set_option Elab.async false

abbrev Choices := Nat → Bool → Channel → Nat

variable (p : CTS.Program) (r : Choices)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

def Valid := ∀n c,r n false c<r n true c ∧ r n true c≤count p (D (index (3*n) c))

theorem Valid.fits (a : Valid p r) (n : Nat) (b : Bool) : Fits p (3*n) (r n b) := by
  intro c
  obtain ⟨u,v⟩ := a n c
  cases b
  · omega
  exact v

def default : Choices := fun _ b _ => b.toNat

theorem valid : Valid p default := by
  intro n c
  exact ⟨Nat.lt_succ_self 0,Nat.two_pow_pos _⟩

def finish (C : Column) (n : Nat) (s : Reader.Cursor) :=
  let out := sense p C (3*n) s.nominal (r n true)
  (out, State.after (Reader.move Q (Reader.register p) (3*n) s out))

def turn (C : Column) (n : Nat) : State → Option Bool × State
  | .after s => finish p r C n s
  | .before f =>
    match sense p C (3*n) f.base (r n false) with
    | none => finish p r C n (specialize p n f)
    | some b => (some b,.before (Sparse.charge p (3*n) f b))

def reg (C : Column) : Nat → State
  | 0 => Sparse.zero
  | n+1 => (turn p r C n (reg C n)).2

def answer (C : Column) (n : Nat) := (turn p r C n (reg p r C n)).1

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X

def Live (n : Nat) : State → Prop
  | .before f => Sparse.Live p w n f ∧ (Q).P∣f.base
  | .after s => s=Sparse.actual p w n

variable {p r}

theorem charged {n : Nat} {f : Credit} (h : Live p w n (.before f)) (b : Bool) :
    (Q).P∣(Sparse.charge p (3*n) f b).base :=
  Nat.dvd_add h.2 (Nat.dvd_mul_right ..)

theorem frame {n : Nat} {f : Credit} (h : Live p w n (.before f)) :
    Ruler.frame X f.base=(Q).deck (3*n) (w.drop n) := by
  have e : (Q).P*(f.base/(Q).P)=f.base := Nat.mul_div_cancel' h.2
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,←e,(Q).offset,h.1.2.2,Queue.Panel.deck]

theorem active (v : Valid p r) (n : Nat) :
    finish p r F n (Sparse.actual p w n)=
      ((tape p w n).head?,State.after (Sparse.actual p w (n+1))) := by
  have a : sense p F (3*n) (Sparse.actual p w n).nominal (r n true)=
      (tape p w n).head? := actual p w (Valid.fits p r v n true)
  simp only [finish,a,Sparse.advance]

theorem driven (v : Valid p r) {n : Nat} {s : State} (h : Live p w n s) :
    let u := turn p r F n s
    u.1=(tape p w n).head? ∧ Live p w (n+1) u.2 := by
  cases s with
  | after c =>
    change c=_ at h
    subst c
    rw [turn,active w v]
    exact ⟨rfl,rfl⟩
  | before f =>
    have a := verdict p w (Valid.fits p r v n false) (frame w h)
    rw [turn,a]
    cases u : (w.drop n).head? with
    | some b =>
      obtain ⟨j,k⟩ := Sparse.still_live p w h.1 0 ((Sparse.original p w h.1 0).trans u)
      exact ⟨j.symm,k,charged w h b⟩
    | none =>
      rw [List.head?_eq_none_iff,List.drop_eq_nil_iff] at u
      have y : specialize p n f=Sparse.actual p w n := by
        rw [show specialize p n=specialize p w.length by rw [Nat.le_antisymm h.1.1 u]]
        exact h.1.2.1
      dsimp only
      rw [y,active w v]
      exact ⟨rfl,rfl⟩

theorem ready (v : Valid p r) (n : Nat) : Live p w n (reg p r F n) := by
  induction n with
  | zero => exact ⟨Sparse.start p w,Nat.dvd_zero _⟩
  | succ n ih => exact (driven w v ih).2

theorem online (v : Valid p r) (n : Nat) :
    answer p r F n=(tape p w n).head? := (driven w v (ready w v n)).1

theorem after_input (v : Valid p r) {n : Nat} (l : w.length<n) :
    reg p r F n=.after (Sparse.actual p w n) := by
  have u := ready w v n
  cases k : reg p r F n with
  | before f =>
    rw [k] at u
    exact False.elim (Nat.not_le_of_gt l u.1.1)
  | after c =>
    rw [k] at u
    exact congrArg State.after u

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
