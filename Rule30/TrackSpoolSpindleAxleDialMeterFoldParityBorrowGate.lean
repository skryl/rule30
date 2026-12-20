import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowRun

/-!
Generated control, updated low bit, borrow and updated high bit.
The high bit uses the same ray before and after subtraction.
A physical change to the borrow alone reverses its active write.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
open Ruler (frame)
open Packet (Has evolve)
set_option maxHeartbeats 1650000
set_option maxRecDepth 6800

def toggle (x : Row) (j : Int) : Row := fun i=>if i=j-172 then !x i else x i
def result (x : Row) (j : Int) :=
  value (frame x 27 (j-176)) (frame x 23 (j-169))
def Operation (x : Row) (j : Int) (h p a : Bool) :=
  let u := frame x 16
  let y := frame x 24
  u (j-176)=h ∧ u (j-167)=p ∧ u (j-160)=a ∧
    frame x 23 (j-169)=(p ^^ a) ∧
    y (j-172)=borrow p a ∧ frame x 27 (j-176)=moved h p a ∧
    result x j=(value h p+4-a.toNat)%4 ∧
    (a=true → toggle y j (j-172)=(!y (j-172)) ∧
      (∀i,i≠j-172 → toggle y j i=y i) ∧
      frame (toggle y j) 3 (j-176)=(!frame x 27 (j-176)))

variable {x : Row} {j : Int} {h p l v e : Bool} {n k : Nat}

theorem altered {s : Nat} (z : Has x (j-176) 7 s) :
    Has (toggle x j) (j-176) 7 (s ^^^ 16) := by
  intro i g
  rw [Nat.testBit_xor,toggle,z i g]
  have a : ∀i : Fin 7,(16:Nat).testBit i.val=decide (i.val=4) := by decide +kernel
  rw [a ⟨i,g⟩]
  by_cases u : i=4
  · subst i
    rw [if_pos (by omega)]
    simp
  rw [if_neg (by omega),decide_eq_false (by dsimp;omega)]
  simp

theorem act (z : Has x (j-176) 48 (old h p l v e)) :
    Operation x j h p (live l v ^^ e) := by
  obtain ⟨c,u,d,a,g,s,m,b,q,t⟩ := table h p l v e
  have f := Dial.advance (b:=17) (clip z 5 (by omega)) 1 c
  have w := Dial.advance (b:=8) (clip z 7 (by omega)) 2 g
  have r := clip z 8 (by omega)
  have i := Dial.advance (b:=1) r 3 m
  rw [←Ruler.add,show 3*5+1=16 by rfl] at f
  rw [←Ruler.add,show 3*7+2=23 by rfl] at w
  rw [←Ruler.add,show 3*8+3=27 by rfl] at i
  rw [show 3*8=24 by rfl] at r
  rw [f 0 (by decide),show j-176+↑(0:Nat)=j-176 by omega] at u
  rw [f 9 (by decide),show j-176+↑(9:Nat)=j-167 by omega] at d
  rw [f 16 (by decide),show j-176+↑(16:Nat)=j-160 by omega] at a
  rw [w 7 (by decide),show j-176+↑(7:Nat)=j-169 by omega] at s
  rw [r 4 (by omega),show j-176+↑(4:Nat)=j-172 by omega] at b
  rw [i 0 (by decide),show j-176+↑(0:Nat)=j-176 by omega] at q
  refine ⟨u,d,a,s,b,q,?_,?_⟩
  · rw [result,s,q,sub]
  intro enabled
  have y := Dial.advance (b:=1) (altered (s:=(Weighted.chunk 48 (old h p l v e) 8).2)
    (x:=frame x 24) (j:=j) (fun i g=>r i (by omega))) 3 (by decide)
  have o := y 0 (by decide)
  rw [show j-176+↑(0:Nat)=j-176 by omega,t enabled] at o
  exact ⟨if_pos rfl,fun _ l=>if_neg l,by rw [q,←o]⟩

theorem Okay.use (g : Okay x j (64*n) v) (u : k≤n) :
    let z := frame x (readAt k)
    Operation z j (upper k) (parity k) (hit k n v) ∧
    Operation (flip z j) j (upper k) (parity k) (!(hit k n v)) := by
  have f := g.ready u
  exact ⟨by simpa [hit] using act f,by simpa [hit] using act (flipped f)⟩

theorem Okay.read (g : Okay x j (64*n) v) (u : k≤n) :
    let z := frame x (readAt k)
    result z j=(k%4+4-(hit k n v).toNat)%4 ∧
    result (flip z j) j=(k%4+4-(!hit k n v).toNat)%4 := by
  have a := g.use u
  rw [←digits k]
  exact ⟨a.1.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.1⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
