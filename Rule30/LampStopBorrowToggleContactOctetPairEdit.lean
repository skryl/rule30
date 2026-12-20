import Rule30.LampStopBorrowToggleContactOctetBoard

/-!
The high control site selects a subsequent operation on the
accumulator. Flipping that generated site at the third visit of a
specific program replaces HIGH by HOLD, leaving the timing source
intact and changing the next raw accumulator.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
open Ruler (frame)
open Packet (Has)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8800

private theorem upper : ∀q : Data, ∀s : Acc, ∀i : Fin 53,
    (code q s).testBit (i.val+2)=(Octet.code true true q).testBit i.val := by
  decide +kernel

private theorem readback : ∀q : Data,∀s : Acc,
    let w := output true q s
    w.testBit 6=true ∧ w.testBit 4=true ∧
    ((w.testBit 5).toNat+2*(w.testBit 3).toNat+4*(w.testBit 2).toNat)%8=q.val ∧
    ((w.testBit 1).toNat+2*(w.testBit 0).toNat)%4=s.val := by decide +kernel

private theorem changed : ∀q : Data,∀s : Acc,∀i : Fin 7,
    (output true (q+4) s).testBit i.val=
      (if i.val=2 then !(output true q s).testBit i.val else
        (output true q s).testBit i.val) := by decide +kernel

variable {x : Row} {j : Int} {q : Data} {s : Acc} {n i k : Nat} {v : Bool}

theorem clocked (h : At x j (128*n) v) (p : Has (frame x 102) (j-199) 55 (code q s)) :
    Clocked (frame x 144) j n v := by
  apply install (q:=q) (b:=true) (d:=true) h
  intro i l
  have e := upper q s ⟨i,l⟩
  dsimp only at e
  rw [←e,show j-197+↑i=j-199+↑(i+2) by omega,p (i+2) (by omega)]

theorem readback_raw (w : Has x (j-199) 7 (output true q s)) :
    Enabled x j ∧ state x j=q ∧ accumulator x j=s := by
  have f := readback q s
  dsimp only at f
  rw [w 6 (by decide),w 4 (by decide),w 5 (by decide),w 3 (by decide),w 2 (by decide),
      w 1 (by decide),w 0 (by decide),
      show j-199+↑(6:Nat)=j-193 by omega,show j-199+↑(5:Nat)=j-194 by omega,
      show j-199+↑(4:Nat)=j-195 by omega,show j-199+↑(3:Nat)=j-196 by omega,
      show j-199+↑(2:Nat)=j-197 by omega,show j-199+↑(1:Nat)=j-198 by omega,
      show j-199+↑(0:Nat)=j-199 by omega] at f
  exact ⟨⟨f.1,f.2.1⟩,Fin.ext f.2.2.1,Fin.ext f.2.2.2⟩

theorem highEdit (w : Has x (j-199) 7 (output true q s)) :
    Has (toggle x j 4) (j-199) 7 (output true (q+4) s) := by
  intro r e
  have g := changed q s ⟨r,e⟩
  dsimp only at g
  rw [g,w r e,toggle,put,cell,show (4:Slot).val=4 by rfl]
  split
  · rename_i c
    have t : j-199+↑r=j-193-↑(4:Nat) := by omega
    rw [t,if_pos rfl]
  rw [if_neg (by omega)]

theorem redirected (h : Clocked x j n v) (w : Has x (j-199) 7 (output true q s))
    (l : 0<n) (u : k≤n) :
    Has (frame (toggle x j 4) (12288*k)) (j-199) 7
      (output (Stride.output true (decide (k=n)) v) (go (q+4) s k).1 (go (q+4) s k).2) := by
  obtain ⟨a,b,c⟩ := readback_raw (highEdit w)
  have g := live (h.flip 4) a l u
  rwa [b,c] at g

theorem reprogram (h : At x j (128*n) v) (p : Has (frame x 102) (j-199) 55 (code q s))
    (l : i<n) (e : i+k≤n) :
    let issued := go q s i
    let new := go (issued.1+4) issued.2 k
    Has (Rule30.run (intervene x j i 4) (12288*k)) (j-199+↑(observation (i+k))) 7
      (output (Stride.output true (decide (i+k=n)) v) new.1 new.2) := by
  have c := (clocked h p).stable (Nat.le_of_lt l)
  rw [←Ruler.add] at c
  have g := seen h p (Nat.le_of_lt l)
  rw [decide_eq_false (Nat.ne_of_lt l),show Stride.output true false v=true by rfl] at g
  have a := redirected c g (by omega) (k:=k) (by omega)
  have d : toggle (frame x (144+12288*i)) j 4=view (intervene x j i 4) (observation i) := by
    change toggle (frame x (observation i)) j 4=_
    funext r
    rw [toggle,put,view,intervene,toggle,put,cell,cell]
    split
    · rw [if_pos (by omega),frame,
        show j-193-↑(4:Slot).val+↑(observation i)=
          j+↑(observation i)-193-↑(4:Slot).val by omega]
    rw [if_neg (by omega),frame,Int.add_comm r]
  rw [d,focus,show decide (k=n-i)=decide (i+k=n) by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega] at a
  dsimp only
  intro r w
  have z := a r w
  rw [view,frame,show ↑(observation i)+(j-199+↑r)+↑(12288*k)=
    j-199+↑(observation (i+k))+↑r by unfold observation;omega] at z
  exact z

theorem exampleChange (n : Nat) (v : Bool) (l : 3≤n) :
    let x := board n v 2 0
    let b := Stride.output true (decide (3=n)) v
    Has (Rule30.run x 24720) 24577 7 (output true 0 1) ∧
    Has (Rule30.run x 37008) 36865 7 (output b 3 3) ∧
    Has (Rule30.run (intervene x 56 2 4) 12288) 36865 7 (output b 7 1) := by
  obtain ⟨u,p⟩ := ready n v 2 0
  have r := observed n v 2 0 (k:=2) (by omega)
  rw [decide_eq_false (show 2≠n by omega)] at r
  have a := observed n v 2 0 (k:=3) l
  have c := reprogram u p (i:=2) (k:=1) (by omega) (by omega)
  dsimp only at c ⊢
  rw [show observation 2=24720 by rfl,show site 2=24577 by rfl,
      show go 2 0 2=(0,1) by decide,show Stride.output true false v=true by rfl] at r
  rw [show observation 3=37008 by rfl,show site 3=36865 by rfl,
      show go 2 0 3=(3,3) by decide] at a
  rw [show 12288*1=12288 by rfl,show (56:Int)-199+↑(observation (2+1))=36865 by rfl,
      show go ((go 2 0 2).1+4) (go 2 0 2).2 1=(7,1) by decide] at c
  exact ⟨r,a,c⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
