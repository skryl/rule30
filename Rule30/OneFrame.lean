import Rule30.OneCells
import Rule30.CompassCaliperDrift

/-!
Each ordinary row starts at ray −1 and ends at the leftmost one.
The row delimiter carries no choice of address. The initial extent
is a property of the supplied finite patch. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (panel code launch)
open ForwardTandem (opening)
open Ruler (frame)
open Center (Edge)
open Plan (Target)

abbrev Film := Nat → Line

def Framed (x : Row) (L : Film) :=
  ∀ t : Nat, ∃ m : Nat, Edge (frame x t) (-2-↑m) ∧ L t=line (frame x t) m

theorem unique {x : Row} {L M : Film} (g : Framed x L) (h : Framed x M) : L=M := by
  funext t
  obtain ⟨m,a,b⟩ := g t
  obtain ⟨n,c,d⟩ := h t
  have e : m=n := by
    by_cases l : m<n
    · have o := a.2 _ (by omega : -2-(↑n:Int)< -2-↑m)
      rw [c.1] at o
      contradiction
    by_cases v : n<m
    · have o := c.2 _ (by omega : -2-(↑m:Int)< -2-↑n)
      rw [a.1] at o
      contradiction
    omega
  rw [b,d,e]

variable (p : Target) (w : Word)

def row := (code p.prog).row (seed p w)
def origin := launch 0 (seed p w)

def extent (t : Nat) := 2*(period p.prog*origin p w)+2*t
def movie (t : Nat) := line (frame (row p w) t) (extent p w t)

theorem base : row p w=(panel p.prog).stream (origin p w) :=
  Queue.encoded p.prog (seed p w)

theorem framed : Framed (row p w) (movie p w) := by
  intro t
  refine ⟨extent p w t,?_,rfl⟩
  rw [base]
  have h := Caliper.shift (Caliper.leftmost p.prog (origin p w)) t
  rw [show -2-(↑(extent p w t):Int)=Caliper.edge p.prog (origin p w)-2*↑t by
    unfold extent period Caliper.edge Caliper.width;omega]
  exact h

def beginAt := now p 0 (seed p w)

theorem origin_next : ForwardTandem.opening 0 (seed p w)=origin p w+1 := rfl

theorem first_time : beginAt p w=unit p.prog*(origin p w+1) := rfl

def tick (n : Nat) := period p.prog+2*n

theorem length_at (n : Nat) : extent p w (tick p n)=4*(beginAt p w+n) := by
  rw [extent,tick,two,first_time,Nat.mul_assoc 2,Nat.mul_succ]
  omega

theorem clock_at (n : Nat) :
    active p (beginAt p w+n)=active p n := by
  rw [active,active,first_time,Nat.mul_add_mod_self_left]

theorem strobe_at (n : Nat) (e : active p n=true) :
    let i := beginAt p w+n
    frame (row p w) (tick p n)=(panel p.prog).stream (i/unit p.prog) := by
  dsimp only
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero (of_decide_eq_true e)
  have a : tick p (unit p.prog*k)=period p.prog*(k+1) := by
    rw [tick,Nat.mul_succ,two,Nat.mul_assoc 2]
    omega
  rw [a,base]
  have h := (panel p.prog).clock (origin p w) (k+1)
  rw [first_time,←Nat.mul_add,Nat.mul_div_cancel_left _ (by have := min_unit p.prog;omega),
    show origin p w+1+k=origin p w+(k+1) by omega]
  exact h

end Rule30.One
