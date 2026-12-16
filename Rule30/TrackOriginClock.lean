import Rule30.TrackOriginLiteral

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

open TrackClock

theorem scale (p : CTS.Program) (w : Word) :
    (board p w).P = 2^(w.length+1)*(panel p).P := by
  have e : 0<(data p).length := by
    rw [Rotor.Front.Pair.Compass.Queue.length]
    exact Nat.mul_pos (Nat.succ_pos _) p.positive
  change 2*2^((tag p w).length+2-3)*2^4=2^(w.length+1)*(2*2^((data p).length+2-3)*2^4)
  simp only [←Nat.pow_succ',←Nat.pow_add]
  apply congrArg (Nat.pow 2)
  simp only [tag,List.length_cons,List.length_append]
  omega

theorem date (h : line p w k≠[]) :
    dates p w k=age p w + 2^(w.length+1)*strobes p w k := by
  rw [dates,pulse,agrees p w h]
  unfold source
  rw [identified,scale,Nat.mul_assoc]
  rfl

theorem rises (live : ∀ j,line p w j≠[]) (k : Nat) :
    dates p w k<dates p w (k+1) := by
  rw [date (live _),date (live _)]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (increases p w k) (Nat.two_pow_pos _)) _

theorem acceptsGap (live : ∀ j,line p w j≠[]) (k : Nat) :
    accepts (gap (dates p w) k) ↔ accepts (gap (strobes p w) k) := by
  rw [gap,date (live _),date (live _),Nat.add_sub_add_left,←Nat.mul_sub,TrackClock.scaled]
  rfl

theorem timing (live : ∀ j,line p w j≠[]) (k : Nat) :
    hit (dates p w) k ↔ hit (strobes p w) k := by
  simp only [hit,acceptsGap live]

theorem episodes (live : ∀ j,line p w j≠[]) (k : Nat) :
    block (dates p w) k ↔ block (strobes p w) k := by
  simp only [block,firing,lateHit,timing live]

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def literalClock := dates Latch.Script.program (Latch.Script.tape q s)
def loaded := (literal Latch.Script.program).row (Latch.Script.tape q s)

theorem live (j : Nat) : line Latch.Script.program (Latch.Script.tape q s) j≠[] :=
  (Latch.Script.correct q s).ongoing j

theorem recurring :
    (∃t,∀i,hit (literalClock q s) (t+i) ↔ i%40=0) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  simp only [literalClock,timing (live q s)]
  exact repeatResult q s

theorem intermittent (start : Nat → Nat) (later : ∀t,∃i,t≤start i) :
    (∃i,block (literalClock q s) (start i)) ↔ Halts (Two.step q) (Two.stopped q) s := by
  simp only [literalClock,episodes (live q s)]
  exact TrackClock.intermittent q s start later

theorem late (k : Nat) :
    reports (fun j => literalClock q s (k+j)) ↔ Halts (Two.step q) (Two.stopped q) s := by
  simp only [reports,literalClock,lateHit,timing (live q s)]
  simpa only [reports,lateHit] using lateStart q s k

end Rule30.TrackOrigin
