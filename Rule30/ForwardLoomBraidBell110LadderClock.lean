import Rule30.ForwardLoomBraidBell110LadderWest

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def space (n : Nat) (d : Int) (t : Nat) := d.toNat+111+2*span n+2*t

def delta (n : Nat) (east : Row) (d : Int) (t r : Nat) :=
  Ruler.frame (install n east) t (d-↑r) ^^ install n east (d-↑r)

def address (n : Nat) (east : Row) (d : Int) (t : Nat) :=
  Odometer.first (delta n east d t) (space n d t)

theorem eastward (n : Nat) (east : Row) (i : Int) (g : 0≤i) : install n east i=east i := by
  rw [install,if_neg (by omega),if_neg (by omega)]

theorem causal (n : Nat) (east : Row) (t : Nat) (i : Int) (g : 0≤i) :
    Ruler.frame (install n east) t i=Ruler.frame east t i :=
  Ruler.same (a:=0) (eastward n east) t i g

theorem fixed (n : Nat) (east : Row) (d : Int) (P : Nat)
    (g : 0≤d) (h : ∀i≥d,Ruler.frame east P i=east i) :
    ∀i≥d,Ruler.frame (install n east) P i=install n east i := by
  intro i l
  rw [causal _ _ _ _ (by omega),h _ l,eastward _ _ _ (by omega)]

theorem odd (P : Nat) (u : P%101≠0) (j : Nat) : (P*2^j)%101≠0 := by
  induction j with
  | zero => simpa using u
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

theorem changed (n : Nat) (east : Row) (d : Int) (t : Nat) (o : t%101≠0)
    (v : ∀i≥d,Ruler.frame (install n east) t i=install n east i) :
    Ruler.frame (install n east) t (d-↑(address n east d t)) ≠
      install n east (d-↑(address n east d t)) := by
  intro q
  have e : delta n east d t (address n east d t)=false := by rw [delta,q,Bool.xor_self]
  obtain ⟨_,before,last⟩ := Odometer.first_spec (delta n east d t) (space n d t)
  have f : address n east d t=space n d t := last e
  have h (i : Int) (l : d-↑(space n d t)≤i) :
      Ruler.frame (install n east) t i=install n east i := by
    by_cases u : d≤i
    · exact v i u
    let r := (d-i).toNat
    have a : delta n east d t r=false := by
      have b : r≤address n east d t := by unfold r;omega
      by_cases w : r=address n east d t
      · rw [w];exact e
      exact before r (show r<address n east d t by omega)
    rw [delta,show d-↑r=i by unfold r;omega] at a
    exact (by decide : ∀a b : Bool,(a ^^ b)=false → a=b) _ _ a
  obtain ⟨i,l,ne⟩ := discrepancy n east t o
  apply ne
  rw [Nat.add_comm (span n) t,Ruler.add,Ruler.same h _ _ (by unfold space cut at *;omega)]

def clock (n : Nat) (east : Row) (d : Int) (P E : Nat) (g : 0≤d) (o : P%101≠0)
    (h : ∀i≥d,Ruler.frame east P i=east i) : Clock where
  x := install n east
  d := d
  P := P
  E := E
  B := fun j => address n east d (P*2^j)
  H := fixed n east d P g h
  L := by
    intro j
    apply changed _ _ _ _ (odd P o j)
    have a := fixed n east d P g h
    have b (m : Nat) : ∀i≥d,Ruler.frame (install n east) (P*m) i=install n east i := by
      induction m with
      | zero => rw [Nat.mul_zero,Ruler.origin];intro;intros;rfl
      | succ m ih =>
        intro i l
        rw [Nat.mul_succ,Ruler.add,Ruler.same ih _ _ l,a i l]
    exact b _

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
