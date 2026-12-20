import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderMemory

/-!
The right-moving memory never conflates two different operand pairs,
even between commanded visits. This holds in a window of 12n+1 cells
for all n and every physical tick. The return budget is explicit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
open Carrier (ray)
open Ruler (frame)
set_option maxRecDepth 5300
set_option maxHeartbeats 2100000

def window (x : Row) (n t : Nat) (i : Fin (12*n+1)) :=
  Rule30.run x t (↑t-(i.val:Int))

variable {x y : Row} {w v : Word} {n k t : Nat}

theorem together (a : ∀i≥ -(↑(12*n:Nat):Int),x i=y i) (t l : Nat) (b : t+6*l≤6*n) :
    copy x t l=copy y t l := by
  have e (s : Nat) (g : s≤6*n) : ray x s 0=ray y s 0 := by
    have r := Ruler.same a s (-2*↑s) (by omega)
    simpa only [frame,ray,show (-2:Int)*↑s+↑s=0-↑s by omega] using r
  induction l generalizing t with
  | zero => rfl
  | succ l ih => rw [copy,copy,e t (by omega),e (t+2) (by omega),ih _ (by omega)]

theorem recover {n : Nat} (a : w.length=n) (b : v.length=n)
    (h : window (compact w) n t=window (compact v) n t) : w=v := by
  have d : ∀i≥ -(↑(12*n:Nat):Int),frame (compact w) t i=frame (compact v) t i := by
    intro i l
    by_cases z : 0<i
    · exact (Rule30.Pulse.front (clear _) t _ z).trans (Rule30.Pulse.front (clear _) t _ z).symm
    have f := congrFun h ⟨(-i).toNat,by omega⟩
    simp only [window,show (↑t:Int)-↑(-i).toNat=i+↑t by omega] at f
    exact f
  have r : t≤date n t := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have f := Ruler.same d (date n t-t)
  rw [←Ruler.add,←Ruler.add,Nat.add_sub_of_le r] at f
  have p := together f 0 n (by omega)
  have left := repeatCopy w t
  have right := repeatCopy v t
  rw [a,pass] at left
  rw [b,pass] at right
  exact left.symm.trans (p.trans right)

theorem separate (a : w.length=v.length) (d : w≠v) (t : Nat) :
    ∃i:Fin (12*w.length+1),window (compact w) w.length t i≠window (compact v) w.length t i := by
  apply Classical.byContradiction
  intro h
  exact d (recover rfl a.symm (t:=t) (funext fun i=>
    Classical.byContradiction fun e=>h ⟨i,e⟩))

theorem returnBudget (n : Nat) : period n=4096^n := by
  rw [period,Nat.pow_mul]

theorem reissue (w : Word) (k : Nat) :
    let j := date w.length k
    copy (frame (compact w) j) 0 w.length=w ∧
    read (frame (compact w) j) 0 w.length=first w+second w ∧
    (Rule30.run (compact w) (j+6*w.length) (↑j+4-↑(6*w.length:Nat))=true ↔
      2^w.length≤first w+second w) := by
  refine ⟨repeatCopy w k,repeatAdd w k,?_⟩
  have z := (on w).overflow
  rw [Nat.zero_add,result,show false.toNat=0 by rfl,Nat.add_zero] at z
  have g := repeatCell w k (6*w.length) (by omega) 4 (by decide)
  have y : pass (compact w) w.length k=view (Rule30.run (compact w) (date w.length k)) (date w.length k) := by
    funext i;rw [pass,frame,view,Int.add_comm]
  rw [y,ray,Guard.probe,frame,←run_add] at g
  rw [show (↑(date w.length k):Int)+4-↑(6*w.length:Nat)=
      ↑(date w.length k)+(4-↑(6*w.length:Nat))-↑(6*w.length:Nat)+↑(6*w.length:Nat) by omega,g]
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
