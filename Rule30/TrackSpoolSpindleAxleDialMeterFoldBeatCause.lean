import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatPins

/-!
Two single-site tests. At a visit the generated release line changes
the low write. Separately, a change to the stored low bit propagates
through every later visit and changes the high carry on odd distances.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
open Ruler (frame)
open Packet (Has evolve)
open Parity (endMark hit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600

def patch (x : Row) (p : Int) : Row := fun i=>if i=p then !x i else x i
def swap (s : Pair) : Pair := (s.1,!s.2)
def errorAt (d : Nat) (s : Pair) : Pair := (s.1 ^^ Parity.parity d,!s.2)

variable {x : Row} {j : Int} {n k d r : Nat} {a l v : Bool} {s : Pair}

theorem support (x : Row) (p : Int) :
    patch x p p=(!x p) ∧ ∀i,i≠p → patch x p i=x i :=
  ⟨if_pos rfl,fun _ h=>if_neg h⟩

theorem Stored.flip (h : Stored x j a s) :
    Stored (patch x (j-195)) j a (swap s) := by
  have g : ∀a h p : Bool,∀i : Fin 52,
      (pack a (h,!p)).testBit i.val=
        if i.val=1 then !(pack a (h,p)).testBit i.val else (pack a (h,p)).testBit i.val :=
    by decide +kernel
  intro i u
  rw [swap,g a s.1 s.2 ⟨i,u⟩,patch]
  change (if i=1 then !(pack a s).testBit i else (pack a s).testBit i)=_
  simp only [h i u]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem trigger (h : Has x (j-196) 68 (raw s l v)) :
    frame (patch (frame x 42) (j-193)) 2 (j-195)=(!(apply s (Parity.live l v)).2) := by
  obtain ⟨_,_,_,_,c,_,_,_,u⟩ := table s.1 s.2 l v
  have g := clip h 14 (Nat.lt_of_lt_of_le (by decide : 0<7) c)
  rw [show 3*14=42 by rfl] at g
  have z : Has (patch (frame x 42) (j-193)) (j-196) 6
      ((Weighted.chunk 68 (raw s l v) 14).2 ^^^ 8) := by
    intro i t
    rw [Nat.testBit_xor,patch,g i (Nat.lt_of_lt_of_le (by omega : i<7) c)]
    have q : ∀i : Fin 6,(8:Nat).testBit i.val=decide (i.val=3) := by decide +kernel
    rw [q ⟨i,t⟩]
    by_cases m : i=3
    · subst i
      rw [if_pos (by omega)]
      simp
    rw [if_neg (by omega),decide_eq_false (by dsimp;omega)]
    simp
  rw [Dial.advance (b:=2) z 2 (by decide) 1 (by decide),
      show j-196+↑(1:Nat)=j-195 by omega] at u
  exact u

theorem Live.release (h : Live x j n v s) (a : k≤n) :
    let y := frame x (readAt k)
    let u := frame y 42
    let p := j-193
    u p=hit k n v ∧ patch u p p=(!u p) ∧ (∀i,i≠p → patch u p i=u i) ∧
    frame (patch u p) 2 (j-195)=(!(output y j).2) := by
  have w := (h.access a).2.2.2
  refine ⟨w.1,(support _ _).1,(support _ _).2,?_⟩
  rw [w.2]
  exact trigger (h.ready a)

theorem nextError (d : Nat) (s : Pair) :
    dec (errorAt d s)=errorAt (d+1) (dec s) := by
  have q : Parity.parity (d+1)=(!Parity.parity d) := by
    unfold Parity.parity
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  unfold errorAt
  rw [q]
  cases Parity.parity d <;> rcases s with ⟨a,b⟩ <;>
    cases a <;> cases b <;> rfl

theorem Live.altered (h : Live x j n v s) (a : k+d≤n) :
    let y := patch (frame x (readAt k)) (j-195)
    let u := runFrom s (k+d)
    Stored (frame y (6144*d)) j u.2 (errorAt d u) := by
  induction d with
  | zero =>
    have q := (h.read a).flip
    dsimp only
    rw [show 6144*0=0 by rfl,show ∀z,frame z 0=z by intro z;funext i;simp [frame,Rule30.run]]
    simpa [swap,errorAt,Parity.parity] using q
  | succ d ih =>
    have g : Agree (patch (frame x (readAt k)) (j-195)) (frame x (readAt k)) (j-144) :=
      fun i r=>if_neg (by omega)
    have u := g.front (6144*d)
    rw [←Ruler.add,show readAt k+6144*d=readAt (k+d) by unfold readAt poll;omega] at u
    have w := ((h.clocked (k:=k+d) (by omega)).also u).write (ih (by omega))
    rw [←Ruler.add,show 6144*d+6144=6144*(d+1) by omega,nextError] at w
    exact w

theorem Live.carry (h : Live x j n v s) (a : k+d≤n) :
    let y := frame x (readAt k)
    let p := j-195
    patch y p p=(!y p) ∧ (∀i,i≠p → patch y p i=y i) ∧
      initial (frame (patch y p) (6144*d)) j=
        errorAt d (initial (frame x (readAt (k+d))) j) := by
  refine ⟨(support _ _).1,(support _ _).2,?_⟩
  rw [(h.read a).initial]
  exact (h.altered a).initial

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
