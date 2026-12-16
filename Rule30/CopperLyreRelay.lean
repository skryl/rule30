import Rule30.CopperLyreHead

/-! A single-bit intervention on a copy suppresses both the downstream eight-bit flag and all station reports. Ordinary delivery has no intervention. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {p q i r k j : Nat} {w u : Word}

def afterRecord (x : Row) (q i r k : Nat) :=
  word (run (changedRow x q i) (trial k-trial i)) (point r k-1) 8

theorem cutRecord (s : Sent x p) (l : 0<i) (e : p=q+i)
    (h : p=r+k) (a : i<k) : afterRecord x q i r k=124 := by
  apply Cut.packedWord (z:=124)
  intro j g
  rw [shield s l e (by unfold point Meet.offset;omega) (by unfold trial;omega),
    Nat.add_sub_of_le (by unfold trial;omega : trial i≤trial k),
    ←Center.word_bit (run bare (trial k)) (point r k-1) g]
  exact congrArg (fun v : Nat => v.testBit j) (plain r k).symm

/-- A valid head on the ordinary orbit controls the next rail and the station.
The copy with the single flipped cell is used only to test dependence. -/
theorem crossing (e : w=zeros j++true::u) :
    let n := w.length
    let a := n+j+1
    let b := 2*n+j+1
    let z := board w
    pointValue z n a=true ∧ pointValue z 0 b=true ∧
    record z n a=150 ∧ record z 0 b=150 ∧
    tile z n a=6 ∧ tile z 0 b=6 ∧
    (∀k<a,record z n k=124) ∧ (∀k<b,record z 0 k=124) ∧
    afterRecord z n a 0 b=124 ∧
    Quiet (after z n a) ∧ Quiet (after z 0 b) ∧
    First (double (trace z 2)) (endTime b) := by
  have s := choose e
  have t := limits e
  dsimp only
  refine ⟨s.high (by omega) (by omega),s.high (by omega) (by omega),
    marked s (by omega) (by omega),marked s (by omega) (by omega),
    generated s (by omega) (by omega),generated s (by omega) (by omega),
    fun _ b => ordinary s (by omega),fun _ b => ordinary s (by omega),
    cutRecord s (by omega) (by omega) (by omega) (by omega),
    s.veto (by omega) (by omega),s.veto (by omega) (by omega),s.arrives.first⟩

theorem geometry (n j : Nat) :
    trial (2*n+j+1)=trial (n+j+1)+572*n ∧
    point 0 (2*n+j+1)=point n (n+j+1)-286*↑n ∧
    point 0 (2*n+j+1)=597+↑(trial (2*n+j+1))-15 ∧
    trial (2*n+j+1)<endTime (2*n+j+1) := by
  unfold point Meet.offset trial endTime;omega

theorem lowControl (e : w=zeros j++true::u) (l : k<j) :
    First (double (after (board w) w.length (w.length+k+1))) (endTime (2*w.length+k+1)) ∧
    First (double (after (board w) 0 (2*w.length+k+1))) (endTime (2*w.length+k+1)) := by
  have s := choose e
  have a := s.advance (q:=w.length) (i:=w.length+k+1) (by omega)
  rw [show w.length+(w.length+k+1)=2*w.length+k+1 by omega] at a
  exact ⟨a,by simpa using s.advance (q:=0) (i:=2*w.length+k+1) (by omega)⟩

theorem late (e : w=zeros j++true::u) (l : k<2*w.length+j+1) :
    ∀z≤point 0 k+6, run (board w) (trial k) z=run bare (trial k) z := by
  intro z h
  exact (choose e).unchanged (by unfold point Meet.offset at h;unfold trial pos;omega)

end Rule30.Copper.Lyre
