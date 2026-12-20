import Rule30.LampStopBorrowToggleContactOctetWideRun

/-!
A live seven-wire program. At every active visit the current three
bits choose an instruction. The same visit rewrites the instruction
register, which will choose the following command. All four choices
of the two control wires are admitted.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8900

def acc (x : Row) (j : Int) : Acc :=
  ⟨((x (j-198)).toNat+2*(x (j-199)).toNat)%4,by omega⟩

def go (b d : Bool) (q : Data) (s : Acc) : Nat → Data × Acc
  | 0 => (q,s)
  | k+1 => let w := go b d q s k; (advance b d w.1,execute b d w.1 w.2)

private def patch (x : Row) (j : Int) (b d : Bool) (q : Data) (s : Acc) : Row := fun r =>
  if r<j-192 then (code b d q s).testBit (r-(j-199)).toNat else x r

private theorem high : ∀b d : Bool,∀q : Data, ∀s : Acc, ∀i : Fin 55, 7≤i.val →
    (code b d q s).testBit i.val=(Port.seed >>> 1).testBit (i.val-7) := by decide +kernel

private theorem upper : ∀b d : Bool,∀q : Data, ∀i : Fin 53, 5≤i.val →
    (Octet.code b d q).testBit i.val=(Port.seed >>> 1).testBit (i.val-5) := by decide +kernel

variable {x y : Row} {j : Int} {q : Data} {s : Acc} {n k : Nat} {v b d : Bool}

private theorem patchFits (p : Has x (j-197) 53 (Octet.code b d q))
    (m e : Bool) (a : Data) (c : Acc) :
    Has (patch x j m e a c) (j-199) 55 (code m e a c) := by
  intro i l
  rw [patch]
  split
  · rw [show (j-199+↑i-(j-199)).toNat=i by omega]
  have y : 7≤i := by omega
  have g := high m e a c ⟨i,l⟩ y
  have w := upper b d q ⟨i-2,by omega⟩ (by change 5≤i-2;omega)
  dsimp only at g w
  rw [show j-199+↑i=j-197+↑(i-2) by omega,←p (i-2) (by omega),g,w]
  rw [show i-7=i-2-5 by omega]

theorem scan (h : Timing x j n v) (p : Has x (j-199) 55 (code b d q s)) (l : k≤n) :
    Has (frame x (12288*k)) (j-199) 55
      (code b d (go b d q s k).1 (go b d q s k).2) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,go];exact p
  | succ k ih =>
    have z : Sweep (frame x (12288*k)) j := by
      intro t e
      exact (h.later (i:=k) (by omega)).drive _ (by omega)
    rw [Nat.mul_succ,Ruler.add,go]
    exact write z (ih (by omega))

theorem shows (h : Timing x j n v) (p : Has x (j-199) 55 (code b d q s)) (l : k≤n) :
    Has (frame x (42+12288*k)) (j-199) 7
      (output (Stride.output b (decide (k=n)) v) d (go b d q s k).1 (go b d q s k).2) := by
  have g := (scan h p l).append (m:=16) (b:=Parity.phase (decide (k=n)) v)
    (by rw [show j-199+↑(55:Nat)=j-144 by omega];exact h.phase k l)
  obtain ⟨u,w⟩ := receive b d (decide (k=n)) v (go b d q s k).1 (go b d q s k).2
  have a := (clip g 14 (Nat.lt_of_lt_of_le (by decide : 0<7) u)).replace u w
  rw [←Ruler.add,show 12288*k+3*14=42+12288*k by omega] at a
  exact a

theorem live (h : Clocked x j n v) (w : Has x (j-199) 7 (output b d q s))
    (l : 0<n) (u : k≤n) :
    Has (frame x (12288*k)) (j-199) 7
      (output (Stride.output b (decide (k=n)) v) d (go b d q s k).1 (go b d q s k).2) := by
  obtain ⟨z,b',d',q',t,p,r⟩ := h
  have east : ∀i,j-192≤i → patch z j b d q s i=z i := by
    intro i f
    rw [patch,if_neg (by omega)]
  have claim := fun {k} => shows (t.also east) (k:=k) (patchFits p b d q s)
  have first := claim (k:=0) (Nat.zero_le n)
  simp only [Nat.mul_zero,Nat.add_zero,decide_eq_false (by omega : 0≠n),Stride.output,
    Bool.false_and,Bool.xor_false,go] at first
  have same : ∀i,j-199≤i → x i=frame (patch z j b d q s) 42 i := by
    intro i g
    by_cases f : j-192≤i
    · exact (r i f).trans (Ruler.same east _ _ f).symm
    let m := (i-(j-199)).toNat
    have eq : j-199+↑m=i := by unfold m;omega
    have k : m<7 := by unfold m;omega
    have a := (w m k).symm.trans (first m k)
    rw [eq] at a
    exact a
  intro i g
  rw [Ruler.same same _ _ (by omega),←Ruler.add]
  exact claim u i g

private theorem pairBits : ∀a c : Bool, ∀b d : Bool, ∀q : Data,
    let s : Acc := ⟨(a.toNat+2*c.toNat)%4,by omega⟩
    let z := output b d q s
    z.testBit 0=c ∧ z.testBit 1=a ∧
      ∀i : Fin 5, z.testBit (i.val+2)=(Octet.output b d q).testBit i.val := by
  decide +kernel

theorem extend (w : Has x (j-197) 5 (Octet.output b d q)) :
    Has x (j-199) 7 (output b d q (acc x j)) := by
  obtain ⟨a,c,e⟩ := pairBits (x (j-198)) (x (j-199)) b d q
  intro i l
  by_cases z : i=0
  · rw [z,show j-199+↑(0:Nat)=j-199 by omega]
    exact a
  by_cases z : i=1
  · rw [z,show j-199+↑(1:Nat)=j-198 by omega]
    exact c
  have t := e ⟨i-2,by omega⟩
  dsimp only at t
  rw [show i-2+2=i by omega,w (i-2) (by omega),show j-197+↑(i-2)=j-199+↑i by omega] at t
  exact t

theorem follow (h : At x j (128*n) v) (p : Has (frame x 102) (j-197) 53 (Octet.code b d q))
    (e : 0<n) (l : k≤n) :
    let w := go b d q (acc (frame x 144) j) k
    Has (frame x (144+12288*k)) (j-199) 7
      (output (Stride.output b (decide (k=n)) v) d w.1 w.2) := by
  have c := seen h p (k:=0) (Nat.zero_le _)
  simp only [Nat.mul_zero,Nat.add_zero,decide_eq_false (by omega : 0≠n),Stride.output,
    Bool.false_and,Bool.xor_false,runReg] at c
  rw [Ruler.add]
  exact live (install h p) (extend c) e l

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide
