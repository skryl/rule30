import Rule30.GridRevisitPhaseForkXor

/-!
One generated register bit both selects an arm and enters the next
XOR. The delay caused by that arm is kept. The loop can run forever
on a common periodic supply with no rewrites by the observer.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Fetch (Idle Signal)

def drop (f : Bits) (n : Nat) : Bits := fun i => f (n+i)
def Cell (x : Row) (j : Int) (p : Nat) (b : Bool) :=
  Cold x j p [true] ∧ Tail x (j-1194) (p+13) b
def Stream (x : Row) (j : Int) (p : Nat) (f : Bits) :=
  ∀n : Nat, Cell x (j-5511*↑n) (p+85*n) (f n)
def Live (x : Row) (j : Int) (d : Bool) (f : Bits) :=
  Tap.Core x j d ∧ Tail x j 531 (f 0) ∧ Stream x (j-4317) 603 (drop f 1)

def value (d : Bool) (f : Bits) : Nat → Bool
  | 0 => d
  | n+1 => value d f n ^^ f n

def charge (d : Bool) (f : Bits) : Nat → Nat
  | 0 => 0
  | n+1 => charge d f n + (!(value d f n)).toNat

def elapsed (d : Bool) (f : Bits) (n : Nat) := 4097*n+34*charge d f n

variable {x y : Row} {j : Int} {p q t : Nat} {b d : Bool} {f : Bits}

theorem Cell.wait (h : Cell x j p b) (a : Idle x j p t) :
    Cell (frame x t) j (p+t) b ∧ Idle x (j-5511) (p+85) t := by
  obtain ⟨u,v⟩ := h.2.wait (Fetch.previous h.1 a)
  rw [show p+13+t=p+t+13 by omega] at u
  rw [show j-1194-4317=j-5511 by omega,show p+13+72=p+85 by omega] at v
  exact ⟨⟨h.1.wait a,u⟩,v⟩

theorem Stream.wait (h : Stream x j p f) (a : Idle x j p t) (l : (p+t)%34=q%34) :
    Stream (frame x t) j q f := by
  have z (n : Nat) : Idle x (j-5511*↑n) (p+85*n) t := by
    induction n with
    | zero => simpa using a
    | succ n ih =>
      rw [show j-5511*↑(n+1:Nat)=j-5511*↑n-5511 by omega,
        show p+85*(n+1)=p+85*n+85 by omega]
      exact ((h n).wait ih).2
  intro n
  have m := ((h n).wait (z n)).1
  exact ⟨m.1.rephase (by omega),m.2.rephase (by omega)⟩

theorem Stream.congr (h : Stream x j p f) (l : ∀i<j,x i=y i) : Stream y j p f :=
  fun n => ⟨(h n).1.congr (fun i u => l _ (by omega)),
    (h n).2.congr (fun i u => l _ (by omega))⟩

theorem Stream.more (h : Stream x j p f) : Stream x (j-5511) (p+85) (drop f 1) := by
  intro n
  rw [drop,show j-5511-5511*↑n=j-5511*↑(1+n:Nat) by omega,
    show p+85+85*n=p+85*(1+n) by omega]
  exact h _

theorem Stream.enter (h : Stream x j p f) (a : Signal x j p t d) :
    Live (frame x (t+500)) (j-1194) d f := by
  have v : Cell x j p (f 0) := by simpa using h 0
  obtain ⟨e,g⟩ := Fetch.sample a v.1
  have u : (p+13+(t+500))%34=531%34 := by
    have z : (lag d+18)%34=(out d).phase%34 := by cases d <;> decide
    have y' := a.2.2
    omega
  obtain ⟨w,r⟩ := v.2.wait (t:=t+500) (fun i l => g.1 i (by omega))
  rw [show j-1194-4317=j-5511 by omega,show p+13+72=p+85 by omega] at r
  rw [Live,show j-1194-4317=j-5511 by omega]
  exact ⟨e,w.rephase u,h.more.wait r (by omega)⟩

theorem Live.write (h : Live x j d f) (b : Bool) :
    Live (put x (j+519) b) j b f := by
  refine ⟨h.1.write b,h.2.1.congr ?_,h.2.2.congr ?_⟩ <;>
    intro i l <;> rw [put,if_neg (by omega)]

theorem Live.next (h : Live x j d f) :
    Live (frame x (period d)) (j-5511) (d ^^ f 0) (drop f 1) := by
  have v := h.2.2.enter (h.2.1.send h.1)
  rwa [show period d-500+500=period d by unfold period;omega,
    show j-4317-1194=j-5511 by omega] at v

theorem Live.iterate (h : Live x j d f) (n : Nat) :
    Live (frame x (elapsed d f n)) (j-5511*↑n) (value d f n) (drop f n) := by
  induction n with
  | zero =>
    rw [show elapsed d f 0=0 by simp [elapsed,charge],Ruler.origin,
      show j-5511*↑(0:Nat)=j by omega,value,show drop f 0=f by funext i;simp [drop]]
    exact h
  | succ n ih =>
    have y' := ih.next
    rw [←Ruler.add,show elapsed d f n+period (value d f n)=elapsed d f (n+1) by
      unfold elapsed period;rw [charge];omega,
      show j-5511*↑n-5511=j-5511*↑(n+1:Nat) by omega,
      show drop f n 0=f n by simp [drop],
      show drop (drop f n) 1=drop f (n+1) by funext i;unfold drop;rw [←Nat.add_assoc]] at y'
    exact y'

end Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
