import Rule30.PentaTollPrintFlip

/-! Both literal edits rerun the complete physical vector and
the generated command. The modified departure is proved directly
from those same rows. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
open Five (Device)
open Binary (state edge)
set_option Elab.async false
variable {x y : Row} {i : Nat} {z : Nat → Table} {v : Data} {p : Pair} {j : Bool}

def stageAt (x : Row) (i : Nat) (j : Bool) :=
  Fir.view (edge x i j.toNat (period*i+208)) (-96)

theorem resume (x : Row) (i : Nat) (j : Bool) (n : Nat) :
    edge x i j.toNat (period*i+169+n)=run (edge x i j.toNat (period*i+169)) n := by
  exact edge.resumes _ (by unfold Binary.date;cases j <;> simp) _

theorem rear (x : Row) (i : Nat) (j : Bool) (n : Nat) :
    edge x i j.toNat (period*i+208+n)=run (edge x i j.toNat (period*i+208)) n := by
  exact edge.resumes _ (by unfold Binary.date;cases j <;> simp) _

theorem modified (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) :
    (emit (onWire (z i).flag) first (z i).codes).Live (stageAt (board z v) i j)
      (Wire.splice (future z v i)) (first (changed (v i) j)) := by
  have g := replaced z v i j
  have q := Device.Live.split g
  have a := q.2
  rw [show (Device.ask (changed (v i) j).2).cost=3 by rfl,frame,drift,Fir.view_run] at a
  have e (x : Row) : Fir.view (Fir.view x (-78)) (-6*↑(3:Nat))=Fir.view x (-96) := by
    funext k
    rw [Fir.view,Fir.view,Fir.view]
    congr 1;omega
  rw [e,←resume] at a
  exact a

theorem still (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) :
    let m := edge (board z v) i j.toNat
    (List.range 62).map (fun k => m (period*i+time k) (pos k))=
      written (z i).codes (changed (v i) j) := by
  have q := reads initial (modified z v i j)
  rw [(z i).size] at q
  dsimp only
  rw [←q,output]
  refine List.map_congr_left ?_
  intro k _
  rw [observe,stageAt,Fir.view_run,Fir.view,←rear,time,pos]
  congr 1 <;> omega

theorem issued (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) :
    let m := edge (board z v) i j.toNat
    Splice.Signal.Ready (Fir.view (m (period*i+10010)) (-4620)) false
      (some ((z i).flag (changed (v i) j))) (Wire.finish (future z v i)) := by
  have g := modified z v i j
  have q := (emit (onWire (z i).flag) first (z i).codes).run g
  rw [result initial,show (emit (onWire (z i).flag) first (z i).codes).tape.length=754 by
    change (emit _ _ _).cost=754
    rw [cost,(z i).size],frame,drift,stageAt,Fir.view_run,←rear] at q
  have e (x : Row) : Fir.view (Fir.view x (-96)) (-6*↑(754:Nat))=Fir.view x (-4620) := by
    funext k
    rw [Fir.view,Fir.view,Fir.view]
    congr 1;omega
  rw [e] at q
  exact q

end Rule30.Penta.Toll.Chart
