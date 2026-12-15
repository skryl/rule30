import Rule30.ForwardLoomGlassEdit

/-! Either local edit also invalidates the parse at all subsequent
legal command launches, each compared at its original physical date. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision digit)
open Rotor.Front.Pair.Compass.Queue (launch aligned)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

variable {c : Clock} {i j k n m : Nat} {w v : Word} {x : Row} {p : Int}

theorem high (e : 2^j∣c.E+n) (g : j≤k) (a : c.parse x k v=true)
    (l : c.tap j<p) (u : p≤c.d) : x p=c.row n p := by
  have d : j<precision k v := by unfold precision;omega
  have h := (c.band ..).mp a p (Int.lt_trans (c.decreasing d) l) u
  let z := c.offset (launch k v) (precision k v)
  have b : (c.E+z)%2^j=(c.E+n)%2^j := by
    unfold z
    obtain ⟨r,t⟩ := Nat.pow_dvd_pow 2 (Nat.le_of_lt d)
    have f : 2^j ∣ launch k v := Nat.dvd_trans (Nat.pow_dvd_pow _ g) (aligned ..)
    rw [c.offset_age,t,Nat.mul_assoc,Nat.add_mul_mod_self_left,
      Nat.mod_eq_zero_of_dvd f,Nat.mod_eq_zero_of_dvd e]
  have s := ForwardLoom.History.cancel (Nat.two_pow_pos _) b
  exact h.trans ((c.band ..).mp ((c.residue ..).mpr s) p l u)

theorem disrupt (e : c.E+n=launch (3*j) w) (l : i<j)
    (b : slot c i-1≤p) (u : p≤slot c i)
    (a : Rightmost x (c.row n) p) (k : Nat) (v : Word) :
    c.parse x (3*k) v=false := by
  apply Bool.eq_false_iff.mpr
  intro y
  have g : p≤c.d := by have := bound c i;omega
  have d : c.tap (3*i+3)<p := by
    have z := c.decrease (3*i+1+1)
    have t := c.decrease (3*i+1)
    unfold slot at b
    rw [show 3*i+3=3*i+1+1+1 by omega]
    omega
  by_cases s : i<k
  · have f : 2^(3*i+3)∣c.E+n := by
      rw [e]
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : 3*i+3≤3*j)) (aligned ..)
    exact a.1 (high f (by omega) y d g)
  have h := short (n:=n) (j:=3*k+1) y (by unfold precision;omega) (fun r t => a.2 r (by
    have z : slot c i≤c.tap (3*k+1) := by
      by_cases m : k=i
      · rw [m];exact Int.le_refl _
      exact Int.le_of_lt (c.decreasing (by omega))
    omega))
  have f : 2^(3*k+1)∣launch (3*j) w :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : 3*k+1≤3*j)) (aligned ..)
  rw [e,digit,Nat.mod_eq_zero_of_dvd f] at h
  exact Nat.ne_of_gt (Nat.two_pow_pos _) h.symm

theorem later (e : c.E+(n+m)=launch (3*j) w) (l : i<j)
    (b : slot c i-1≤p) (u : p≤slot c i) (k : Nat) (v : Word) :
    c.parse (frame (change (c.row n) p) (c.P*m)) (3*k) v=false := by
  apply disrupt e l b u
  rw [Clock.add]
  exact Ruler.front (rightmost ..) _

end Rule30.ForwardLoom.Glass
