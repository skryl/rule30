import Rule30.LampStopBorrowToggleContactOctetChainRun

/-!
The three successive registers occupy nine adjacent sites.
During each time interval the old instruction and old accumulator
select a new operation on the third register. All three results
are used together at the start of the next interval.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8400

structure Reg where
  q : Data
  s : Acc
  u : Acc
deriving DecidableEq

def Reg.next (p : Reg) (b d : Bool) : Reg :=
  ⟨advance b d p.q, execute b d p.q p.s, apply (route b d p.q p.s) p.u⟩
def Reg.bits (p : Reg) (b d : Bool) := output b d p.q p.s p.u
def Reg.seed (p : Reg) (b d : Bool) := code b d p.q p.s p.u

def go (b d : Bool) (p : Reg) : Nat → Reg
  | 0 => p
  | k+1 => (go b d p k).next b d

theorem split (b d : Bool) (p : Reg) (i k : Nat) :
    go b d p (i+k)=go b d (go b d p i) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,go,ih,go]

variable {x : Row} {j : Int} {p : Reg} {n k : Nat} {v b d : Bool}

theorem scan (h : Timing x j n v) (s : Has x (j-201) 57 (p.seed b d)) (l : k≤n) :
    Has (frame x (12288*k)) (j-201) 57 ((go b d p k).seed b d) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,go];exact s
  | succ k ih =>
    have z : Sweep (frame x (12288*k)) j := by
      intro t e
      exact (h.later (i:=k) (by omega)).drive _ (by omega)
    rw [Nat.mul_succ,Ruler.add,go]
    exact write z (ih (by omega))

theorem shows (h : Timing x j n v) (s : Has x (j-201) 57 (p.seed b d)) (l : k≤n) :
    Has (frame x (42+12288*k)) (j-201) 9
      ((go b d p k).bits (Stride.output b (decide (k=n)) v) d) := by
  have g := (scan h s l).append (m:=16) (b:=Parity.phase (decide (k=n)) v)
    (by rw [show j-201+↑(57:Nat)=j-144 by omega];exact h.phase k l)
  obtain ⟨u,w⟩ := receive b d (decide (k=n)) v (go b d p k).q (go b d p k).s (go b d p k).u
  have a := (clip g 14 (Nat.lt_of_lt_of_le (by decide : 0<9) u)).replace u w
  rw [←Ruler.add,show 12288*k+3*14=42+12288*k by omega] at a
  exact a

private def patch (x : Row) (j : Int) (b d : Bool) (p : Reg) : Row := fun r =>
  if r<j-192 then (p.seed b d).testBit (r-(j-201)).toNat else x r

private theorem high : ∀b d : Bool,∀q : Data, ∀s u : Acc,
    code b d q s u >>> 9=Port.seed >>> 1 := by decide +kernel

private theorem upper : ∀b d : Bool,∀q : Data,
    Octet.code b d q >>> 5=Port.seed >>> 1 := by decide +kernel

private theorem patchFits {q : Data} (h : Has x (j-197) 53 (Octet.code b d q))
    (m e : Bool) (a : Reg) :
    Has (patch x j m e a) (j-201) 57 (a.seed m e) := by
  intro i l
  rw [patch]
  split
  · rw [show (j-201+↑i-(j-201)).toNat=i by omega]
  have g := congrArg (fun z : Nat=>z.testBit (i-9))
    ((high m e a.q a.s a.u).trans (upper b d q).symm)
  dsimp only at g
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 9+(i-9)=i by omega,
    show 5+(i-9)=i-4 by omega] at g
  rw [show j-201+↑i=j-197+↑(i-4) by omega,←h (i-4) (by omega)]
  exact g

theorem live (h : Clocked x j n v) (w : Has x (j-201) 9 (p.bits b d))
    (l : 0<n) (u : k≤n) :
    Has (frame x (12288*k)) (j-201) 9
      ((go b d p k).bits (Stride.output b (decide (k=n)) v) d) := by
  obtain ⟨z,b',d',q',t,a,r⟩ := h
  have east : ∀i,j-192≤i → patch z j b d p i=z i := by
    intro i f
    rw [patch,if_neg (by omega)]
  have claim := fun {k} => shows (t.also east) (k:=k) (patchFits a b d p)
  have first := claim (k:=0) (Nat.zero_le n)
  simp only [Nat.mul_zero,Nat.add_zero,decide_eq_false (by omega : 0≠n),Stride.output,
    Bool.false_and,Bool.xor_false,go] at first
  have same : ∀i,j-201≤i → x i=frame (patch z j b d p) 42 i := by
    intro i g
    by_cases f : j-192≤i
    · exact (r i f).trans (Ruler.same east _ _ f).symm
    let m := (i-(j-201)).toNat
    have eq : j-201+↑m=i := by unfold m;omega
    have k : m<9 := by unfold m;omega
    have y := (w m k).symm.trans (first m k)
    rw [eq] at y
    exact y
  intro i g
  rw [Ruler.same same _ _ (by omega),←Ruler.add]
  exact claim u i g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain
