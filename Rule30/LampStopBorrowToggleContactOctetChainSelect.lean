import Rule30.LampStopBorrowToggleContactOctetChainClock

/-!
Repeated causal selection. The three-bit instruction chooses HOLD
or DECREMENT. On the following visit the resulting low accumulator
bit decides the next two-bit output, independently of which of the
two possible instruction values was written back on the first step.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
open Ruler (frame)
open Packet (Has)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 7900

def visit (m : Nat) := 32*m+7
def commandRow (a : Bool) : Reg := ⟨if a then 6 else 4,1,2⟩
def middleRow (a c : Bool) : Reg := ⟨if a then 1 else 7,if a==c then 1 else 0,0⟩
def finalRow (a c : Bool) : Reg :=
  ⟨if a then 4 else 2,if c then 2 else 3,if a==c then 3 else 0⟩

theorem recurrence (m : Nat) : state false true (visit m)=commandRow false := by
  have e : state false true (32*m)=begin false true false := by
    change go true true (begin false true false) (32*m)=_
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ,split,ih]
      decide +kernel
  change go true true (begin false true false) (32*m)=_ at e
  change go true true (begin false true false) (32*m+7)=_
  rw [split,e]
  decide +kernel

theorem options (a c : Bool) :
    command true true (commandRow a).q=(if a then .dec else .hold) ∧
    (commandRow a).next true true=middleRow a false ∧
    (middleRow a c).next true true=finalRow a c ∧
    (finalRow a c).u.val=3*(middleRow a c).s.val := by
  revert a c
  decide +kernel

private theorem changing {z : Row} {p r : Reg} {i : Int} {a : Bool}
    (g : Has z 0 9 (p.bits true true))
    (u : ∀j : Fin 9,(r.bits true true).testBit j.val=
      (if a && decide ((j.val:Int)=i) then !(p.bits true true).testBit j.val
        else (p.bits true true).testBit j.val)) :
    Has (change z i a) 0 9 (r.bits true true) := by
  intro j e
  have w := u ⟨j,e⟩
  dsimp only at w
  rw [w,g j e,change,Int.zero_add]
  cases a <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,
    if_false,if_true,decide_eq_true_eq]
  rw [put]
  split
  · rename_i l;rw [l]
  rfl

theorem firstEdit {z : Row} (g : Has z 0 9 ((commandRow false).bits true true))
    (a : Bool) : Has (change z 5 a) 0 9 ((commandRow a).bits true true) := by
  apply changing g
  cases a <;> decide +kernel

theorem secondEdit {z : Row} {a : Bool} (g : Has z 0 9 ((middleRow a false).bits true true))
    (c : Bool) : Has (change z 3 c) 0 9 ((middleRow a c).bits true true) := by
  apply changing g
  cases a <;> cases c <;> decide +kernel

theorem causal (w : Row) (m : Nat) (a c : Bool) :
    let i := visit m
    let f := frame (Endless.board w false true) (Turn.tick 1 i)
    let g := frame (change f 5 a) 12288
    let h := frame (change g 3 c) 12288
    Has f 0 9 ((commandRow false).bits true true) ∧
    Has (change f 5 a) 0 9 ((commandRow a).bits true true) ∧
    Has g 0 9 ((middleRow a false).bits true true) ∧
    Has (change g 3 c) 0 9 ((middleRow a c).bits true true) ∧
    Has h 0 9 ((finalRow a c).bits true true) ∧
    Aligned h w false true (i+2) := by
  obtain ⟨t,g⟩ := actualSignals w false true (visit m)
  rw [recurrence] at g
  have f := firstEdit g a
  have r := t.change 5 (by decide) a
  have q := r.update f
  rw [(options a c).2.1] at q
  have s := secondEdit q c
  have l := r.next.change 3 (by decide) c
  have p := l.update s
  rw [(options a c).2.2.1] at p
  exact ⟨g,f,q,s,p,l.next⟩

theorem future (w : Row) (m : Nat) (a c : Bool) (k : Nat) :
    let f := frame (Endless.board w false true) (Turn.tick 1 (visit m))
    let g := frame (change f 5 a) 12288
    let h := frame (change g 3 c) 12288
    Has (frame h (12288*k)) 0 9 ((go true true (finalRow a c) k).bits true true) := by
  have z := (causal w m a c).2.2.2.2
  exact (z.2.future z.1 k).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
