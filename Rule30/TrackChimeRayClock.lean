import Rule30.TrackChimeConeEdit

/-! Each tap is an actual light ray carrying a complementary voltage
after one half-period, at every tick. A single physical ray can report
all three queue statuses with at most three raw readings. -/
namespace Rule30.TrackChime.Ray
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem toggle (c : Clock) (j t : Nat) :
    Ruler.frame c.x (t+c.P*2^j) (c.tap j)=(!Ruler.frame c.x t (c.tap j)) := by
  have h : Rightmost (Ruler.frame c.x (c.P*2^j)) c.x (c.tap j) := c.change j
  rw [Nat.add_comm,Ruler.add]
  exact Bool.eq_not_of_ne (Ruler.front h t).1

def depth : Option Bool → Nat
  | some true => 0
  | some false => 1
  | none => 2

def decode (b c d : Bool) : Option Bool := if b==d then some (b==c) else none

variable (p : CTS.Program) (w : Word) (i : Nat)
def level := Cone.rank i + depth (line p w i).head?
def track := (Cone.clock p w).tap (level p w i)
def delay := Cone.lag p w i (depth (line p w i).head?)
def raw (t : Nat) := Ruler.frame (Cone.row p w) t (track p w i)

theorem bounds : 5+3*i≤delay p w i ∧ delay p w i≤4*Cone.half p w i+6 ∧
    track p w i+↑(delay p w i)= -1 := by
  have v := Cone.bounds p w i (depth (line p w i).head?)
  have e : depth (line p w i).head?≤2 := by
    cases (line p w i).head? with
    | none => decide
    | some b => cases b <;> decide
  have z : Cone.half p w i*2^depth (line p w i).head?≤Cone.half p w i*4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e)
  exact ⟨by unfold delay;omega,by unfold delay;omega,v.2.2⟩

theorem rising {j : Nat} (l : i<j) : delay p w i<delay p w j := by
  have v (d : Option Bool) : depth d≤2 := by
    cases d with
    | none => decide
    | some b => cases b <;> decide
  have e : level p w i<level p w j := by
    have := v (line p w i).head?
    unfold level Cone.rank
    omega
  have z : track p w j<track p w i := (Cone.clock p w).decreasing e
  have a := (bounds p w i).2.2
  have b := (bounds p w j).2.2
  omega

theorem period (t : Nat) :
    raw p w i (t+Cone.half p w i*2^depth (line p w i).head?)=(!raw p w i t) := by
  have e := toggle (Cone.clock p w) (level p w i) t
  rw [level,Nat.pow_add,←Nat.mul_assoc] at e
  exact e

theorem pulses (f : Nat → Bool) (q : Nat) (u : Option Bool)
    (e : ∀t,f (t+q*2^depth u)=(!f t)) (t : Nat) :
    decode (f t) (f (t+2*q)) (f (t+4*q))=u ∧
    (f (t+4*q)≠f t ↔ u=none) := by
  cases u with
  | none =>
    have z : f (t+4*q)=(!f t) := by rw [Nat.mul_comm 4];exact e _
    rw [z]
    cases f t <;> cases f (t+2*q) <;> decide
  | some b =>
    cases b
    · have z (k : Nat) : f (k+2*q)=(!f k) := by rw [Nat.mul_comm 2];exact e _
      rw [show t+4*q=t+2*q+2*q by omega,z (t+2*q),z]
      cases f t <;> decide
    have z (k : Nat) : f (k+q)=(!f k) := by
      simpa only [depth,Nat.pow_zero,Nat.mul_one] using e k
    have d (k : Nat) : f (k+2*q)=f k := by
      rw [show k+2*q=k+q+q by omega,z,z,Bool.not_not]
    rw [show t+4*q=t+2*q+2*q by omega,d (t+2*q),d]
    cases f t <;> decide

theorem clear (t : Nat) :
    decode (raw p w i t) (raw p w i (t+2*Cone.half p w i))
      (raw p w i (t+4*Cone.half p w i))=(line p w i).head? :=
  (pulses _ _ _ (period p w i) t).1

theorem breakAt (t : Nat) :
    raw p w i (t+4*Cone.half p w i)≠raw p w i t ↔ line p w i=[] := by
  rw [(pulses _ _ _ (period p w i) t).2]
  cases line p w i <;> simp

end Rule30.TrackChime.Ray
