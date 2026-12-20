import Rule30.LampStopBorrowToggleContactOctetPair

/-!
Read the control and accumulator directly from seven live sites.
No further initialization conditions are needed beyond the eastern
timing source. In particular the two new accumulator sites can carry
any values, and a generated control cell can be changed independently.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

def state (x : Row) (j : Int) : Data := (read x j).val
def accumulator (x : Row) (j : Int) : Acc :=
  ⟨((x (j-198)).toNat+2*(x (j-199)).toNat)%4,by omega⟩

def Enabled (x : Row) (j : Int) := x (j-193)=true ∧ x (j-195)=true

private def patch (x : Row) (j : Int) (q : Data) (s : Acc) : Row := fun r =>
  if r<j-192 then (code q s).testBit (r-(j-199)).toNat else x r

private theorem high : ∀q : Data, ∀s : Acc, ∀i : Fin 55, 7≤i.val →
    (code q s).testBit i.val=(Port.seed >>> 1).testBit (i.val-7) := by decide +kernel

private theorem upper : ∀b d : Bool, ∀q : Data, ∀i : Fin 53, 5≤i.val →
    (Octet.code b d q).testBit i.val=(Port.seed >>> 1).testBit (i.val-5) := by decide +kernel

variable {x y : Row} {j : Int} {q : Data} {s : Acc} {n k : Nat} {v b d : Bool}

private theorem patchFits (p : Has x (j-197) 53 (Octet.code b d q)) (a : Data) (c : Acc) :
    Has (patch x j a c) (j-199) 55 (code a c) := by
  intro i l
  rw [patch]
  split
  · rw [show (j-199+↑i-(j-199)).toNat=i by omega]
  have y : 7≤i := by omega
  have e := high a c ⟨i,l⟩ y
  have w := upper b d q ⟨i-2,by omega⟩ (by change 5≤i-2;omega)
  dsimp only at e w
  rw [show j-199+↑i=j-197+↑(i-2) by omega,←p (i-2) (by omega),e,w]
  rw [show i-7=i-2-5 by omega]

private theorem bits : ∀l m a r f : Bool,
    let q : Data := ⟨(l.toNat+2*m.toNat+4*a.toNat)%8,by omega⟩
    let s : Acc := ⟨(r.toNat+2*f.toNat)%4,by omega⟩
    let w := output true q s
    w.testBit 0=f ∧ w.testBit 1=r ∧ w.testBit 2=a ∧ w.testBit 3=m ∧
      w.testBit 4=true ∧ w.testBit 5=l ∧ w.testBit 6=true := by decide +kernel

theorem initial (h : Enabled x j) :
    Has x (j-199) 7 (output true (state x j) (accumulator x j)) := by
  have f := bits (x (j-194)) (x (j-196)) (x (j-197)) (x (j-198)) (x (j-199))
  dsimp only at f
  intro i u
  have p : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show j-199+↑(0:Nat)=j-199 by omega];exact f.1
  · rw [show j-199+↑(1:Nat)=j-198 by omega];exact f.2.1
  · rw [show j-199+↑(2:Nat)=j-197 by omega];exact f.2.2.1
  · rw [show j-199+↑(3:Nat)=j-196 by omega];exact f.2.2.2.1
  · rw [show j-199+↑(4:Nat)=j-195 by omega,h.2];exact f.2.2.2.2.1
  · rw [show j-199+↑(5:Nat)=j-194 by omega];exact f.2.2.2.2.2.1
  · rw [show j-199+↑(6:Nat)=j-193 by omega,h.1];exact f.2.2.2.2.2.2

theorem live (h : Clocked x j n v) (e : Enabled x j) (l : 0<n) (u : k≤n) :
    let w := go (state x j) (accumulator x j) k
    Has (frame x (12288*k)) (j-199) 7
      (output (Stride.output true (decide (k=n)) v) w.1 w.2) := by
  obtain ⟨z,b,d,q,t,p,r⟩ := h
  let a := state x j
  let c := accumulator x j
  have east : ∀i,j-192≤i → patch z j a c i=z i := by
    intro i f
    rw [patch,if_neg (by omega)]
  have claim := fun {k} => shows (t.also east) (k:=k) (patchFits p a c)
  have first := claim (k:=0) (Nat.zero_le n)
  simp only [Nat.mul_zero,Nat.add_zero,decide_eq_false (by omega : 0≠n),Stride.output,
    Bool.false_and,Bool.xor_false,go] at first
  have same : ∀i,j-199≤i → x i=frame (patch z j a c) 42 i := by
    intro i g
    by_cases f : j-192≤i
    · exact (r i f).trans (Ruler.same east _ _ f).symm
    let m := (i-(j-199)).toNat
    have eq : j-199+↑m=i := by unfold m;omega
    have k : m<7 := by unfold m;omega
    have b := (initial e m k).symm.trans (first m k)
    rw [eq] at b
    exact b
  dsimp only
  intro i g
  rw [Ruler.same same _ _ (by omega),←Ruler.add]
  exact claim u i g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
