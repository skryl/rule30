import Rule30.TransitWestProbe
import Rule30.TransitStreamPair

/-!
A fixed receiver can wait arbitrarily long without a phase-specific
program. At right-moving address 14 put a high marker. After 2n−2
blank cells place a nonzero pair. The marker first drops at tick n.
The bit at address 15 then reads the complement of the first message
cell, independently of the entire remaining suffix.
-/
namespace Rule30.Transit.West.Wait
open Ruler (frame)
open Carrier (ray)
open Gates (Instruction station)

/-- The first bit is the complement of the payload. With that bit
high the second may have either value. -/
structure Message (x : Row) (n : Nat) (b : Bool) : Prop where
  delay : 2≤n
  marker : x 14=true
  gap : ∀ j : Int, 14<j → j<13+2*n → x j=false
  bit : x (13+2*n)= !b
  live : (x (13+2*n) || x (14+2*n))=true

variable {x y : Row} {n t : Nat} {b : Bool} {w : List Instruction}

theorem high (h : x 14=true) (gap : ∀ j : Int, 14<j → j≤14+2*t → x j=false) :
    frame x t 14=true := by
  have r := Stream.hold (x:=x) (a:=14+2*t) (s:=t) (fun i l v => gap i (by omega) v)
  rw [Carrier.ray,show (14:Int)+2*t-2*t=14 by omega,
    show (14:Int)+2*t-↑t=14+↑t by omega,h] at r
  exact r

theorem Message.before (m : Message x n b) (t : Nat) (lt : t<n) : frame x t 14=true :=
  high m.marker (fun j l u => m.gap j l (by omega))

theorem Message.arrival (m : Message x n b) :
    frame x n 14=false ∧ frame x n 15=b := by
  let s := n-1
  have pos := m.delay
  have p : Stream.port 12 s=13+2*n := by unfold Stream.port s;omega
  have q : Stream.port 12 s+1=14+2*n := by omega
  have head : Stream.head 12 s=14+2*n := q
  have r : Stream.Ready x 12 s := ⟨by unfold s;omega,m.marker,
    fun j l v => m.gap j l (by omega)⟩
  have live : (x (Stream.port 12 s) || x (Stream.port 12 s+1))=true := by
    rw [q,p,m.live]
  have l : ray x (s+1) (Stream.head 12 s)=false := by rw [r.contact,live];rfl
  have u : ray x (s+1) (Stream.head 12 s+1)=b := by
    rw [Carrier.advance,show Stream.head 12 s+1-2=Stream.head 12 s-1 by omega,
      show Stream.head 12 s+1-1=Stream.head 12 s by omega,r.old.1,r.old.2,live,p,m.bit]
    simp [localRule]
  rw [show s+1=n by unfold s;omega,head,ray,show (14:Int)+2*n-↑n=14+↑n by omega] at l
  rw [show s+1=n by unfold s;omega,head,ray,show (14:Int)+2*n+1-↑n=15+↑n by omega] at u
  exact ⟨l,u⟩

/-- Only the prefix in the requested readout cone is needed. The
receiver itself is finite on two blank backgrounds. -/
def base (w : List Instruction) (H : Nat) : Row := fun j =>
  if j=14 then true else if 15-2*H≤j ∧ j<14 then station 0 w j else false

def Installed (x : Row) (w : List Instruction) (H : Nat) :=
  ∀ j : Int, 15-2*H≤j → j<14 → x j=station 0 w j

def Armed (w : List Instruction) (H n : Nat) := Installed (frame (base w H) n) w H

variable {H : Nat}

theorem base.installed (w : List Instruction) (H : Nat) : Installed (base w H) w H :=
  fun j lo hi => by rw [base,if_neg (by omega),if_pos ⟨lo,hi⟩]

theorem base.blank (w : List Instruction) (H : Nat) (j : Int) (hi : 14<j) :
    base w H j=false := by simp [base,show j≠14 by omega,show ¬j<14 by omega]

theorem base.high (w : List Instruction) (H t : Nat) : frame (base w H) t 14=true :=
  Wait.high (by simp [base]) (fun j lo _ => base.blank w H j lo)

theorem base.clock (w : List Instruction) (H k : Nat) : Armed w H (2^(2*H)*k) := by
  intro j lo hi
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact base.installed w H j lo hi
  | succ k ih =>
    have q := Cascade.prefix_period (base w H) 14 (base.blank w H) (2*H)
      (2^(2*H)*k) (14-j) (by omega)
    unfold Cascade.frame at q
    rw [Nat.mul_succ,← ih,frame,frame]
    simpa only [show (14:Int)+↑(2^(2*H)*k+2^(2*H):Nat)-(14-j)=
      j+↑(2^(2*H)*k+2^(2*H):Nat) by omega,
      show (14:Int)+↑(2^(2*H)*k:Nat)-(14-j)=j+↑(2^(2*H)*k:Nat) by omega] using q

/-- Waiting cannot disturb the receiver below 14 through the exact
arrival tick. In particular the payload need never be known for setup. -/
theorem Message.untouched (m : Message x n b) (h : Installed x w H) (t : Nat) (ht : t≤n)
    (j : Int) (lo : 15-2*H≤j) (hi : j<14) :
    frame x t j=frame (base w H) t j := by
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin,h j lo hi,base.installed _ _ j lo hi]
  | succ t ih =>
    have lt : t<n := by omega
    rw [tick,tick,ih (by omega) j lo hi]
    by_cases near : j=13
    · rw [near,show (13:Int)+1=14 by decide,m.before _ lt,base.high]
      simp [localRule]
    rw [ih (by omega) (j+1) (by omega) (by omega)]
    by_cases edge : j=12
    · rw [edge,show (12:Int)+2=14 by decide,m.before _ lt,base.high]
    rw [ih (by omega) (j+2) (by omega) (by omega)]

theorem Message.ready (m : Message x n b) (h : Installed x w H) (a : Armed w H n) :
    Installed (frame x n) w H :=
  fun j lo hi => (m.untouched h n (Nat.le_refl _) j lo hi).trans (a j lo hi)

end Rule30.Transit.West.Wait
