import Rule30.DoubleRelayBobbinTrackRetryRailSeek

/-! Reuse the one-integer encoding on the two direct Rail contacts.
The decoded state is transient. No width, rank or tap table is stored. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
open Double (simple)
set_option Elab.async false

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

def phase (t : Nat) (c : Channel) :=
  Double.start p (Sparse.Single.address t) c (Sparse.Single.load p t)+(Q).P*due (3*Sparse.Single.address t) c

def finish (t : Nat) (bits : Bool × Bool) :=
  let n := Sparse.Single.address t
  let v := Double.step p n bits (Sparse.Single.load p t)
  (v.1,Sparse.Single.save p (n+1) v.2)

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "U" => Sparse.trace 0 X
local notation "A" => Double.reg p simple F
local notation "T" => Sparse.Single.record p 0 w
local notation "M" => Double.measure p simple F

theorem matching (n : Nat) :
    Double.step p n (M n (A n)) (A n)=
      Sparse.turn p 0 n (Sparse.pair p 0 n U) (A n) := by
  have h := Double.ready w (Double.available p) n
  cases e : A n with
  | after c =>
    rw [e] at h
    have a : c=Sparse.actual p w n := h.1
    subst c
    rw [Double.step,Double.active w (Double.available p) n _ rfl,
      Sparse.turn,←Sparse.physical,Sparse.active]
  | before f =>
    rw [e] at h
    have y := Double.tentative w (Double.available p) h.1
    have a : Sparse.trit p 0 n (Sparse.pair p 0 n U) f.base=(w.drop n).head? := by
      rw [Sparse.literal,←Sparse.physical]
      exact Sparse.original p w h.1.1 0
    rw [Double.step,y,Sparse.turn,a]
    cases x : (w.drop n).head? with
    | some b => rfl
    | none =>
      have len := x
      rw [List.head?_eq_none_iff,List.drop_eq_nil_iff] at len
      have b : Sparse.specialize p n f=Sparse.actual p w n := by
        rw [show Sparse.specialize p n=Sparse.specialize p w.length by
          rw [Nat.le_antisymm h.1.1.1 len]]
        exact h.1.1.2.1
      have r := Double.reuse p simple F n f h.2 (y.trans x)
      rw [b] at r
      dsimp only
      rw [b,Double.active w (Double.available p) n _ r,←Sparse.physical,Sparse.active]

theorem same (n : Nat) : A n=Sparse.reg p 0 U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Double.reg,Sparse.reg,←ih]
    exact congrArg Prod.snd (matching p w n)

theorem unpack (n : Nat) : Sparse.Single.address (T n)=n ∧ Sparse.Single.load p (T n)=A n := by
  rw [same]
  exact ⟨(Sparse.Single.unpack p 0 w n).1,(Sparse.Single.unpack p 0 w n).2.1⟩

theorem time (n : Nat) (c : Channel) :
    phase p (T n) c=Double.start p n c (A n)+(Q).P*due (3*n) c := by
  rw [phase,(unpack p w n).1,(unpack p w n).2]

theorem decode (n : Nat) :
    finish p (T n) (M n (A n))=((tape p w n).head?,T (n+1)) := by
  have c : A (n+1)=(Double.step p n (M n (A n)) (A n)).2 := rfl
  have h : (Double.step p n (M n (A n)) (A n)).1=(tape p w n).head? :=
    Double.online w (Double.available p) n
  simp only [finish,(unpack p w n).1,(unpack p w n).2,h,←c,same p w (n+1)]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
