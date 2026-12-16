import Rule30.WatchHeadCanalTwinGateRail

/-! A fixed extra 233 zeros suffice to reach the invariant from
each of the three terminating inputs by tick 865 at the latest. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Packet
open Meter.Thirteen
open Two (Data)
open Link (near nearRun)
open Line (ports)
set_option Elab.async false
set_option exponentiation.threshold 600

def pad (e : Row) : Row := fun i => if i≤773 then false else e i
def row (p : Data) (e : Row) (n : Nat) := Line.encoded p (pad e) (n+1)
def west (n : Nat) : Int := 820+533*↑n
def launch (p : Data) := 852+13*(ports p).1.toNat
def arrived (p : Data) := (Cascade.scan 4 (Line.full p) (launch p)).getD 0

variable {x e : Row} {p : Data} {n : Nat}

theorem low (p : Data) (e : Row) (n : Nat) : Lower (row p e n) (west n) 4 := by
  intro i
  rw [row,Line.encoded,near,show -Line.distance (n+1)+(west n-↑i)= -164-↑i by
    unfold Line.distance west;omega]
  exact (Line.mounted p (pad e)).1.1 i

theorem setup (p : Data) (e : Row) (n : Nat) :
    Has (row p e n) (west n+1) 937 (Line.full p) := by
  have f : Has (Line.board p (pad e)) 36 738 Line.tail := by
    intro i l
    by_cases h : i<505
    · exact (Line.mounted p (pad e)).2 _ h
    rw [Line.board,seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),pad,if_pos (by omega)]
    conv => lhs;rw [←show Line.tail%2^505=Line.tail by decide +kernel]
    rw [Nat.testBit_mod_two_pow,decide_eq_false h,Bool.false_and]
  intro i l
  rw [row,Line.encoded,near,show -Line.distance (n+1)+(west n+1+↑i)= -163+↑i by
      unfold Line.distance west;omega]
  exact ((Line.mounted p (pad e)).1.packed.append f) i l

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem launchCheck (p : Data) (l : (ports p).2=true) :
    launch p+72≤937 ∧ (4+launch p)%13=11 ∧
    Cascade.scan 4 (Line.full p) (launch p)=some (arrived p) ∧
    agree 72 (arrived p) wide=true := by
  revert l
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

theorem active (e : Row) (n : Nat) (l : (ports p).2=true) :
    trace (row p e n) (west n) 4 (launch p) ∧
      Carry (run (row p e n) (launch p)) (west n) := by
  obtain ⟨s,c,g,v⟩ := launchCheck p l
  have a := Cascade.scanned (m:=72) (low p e n)
    (fun i u => setup p e n i (by omega)) g
  exact ⟨a.1,a.1.2.phase c,a.2.replace (by decide) v⟩

theorem quiet (e : Row) (n : Nat) (l : (ports p).2=false) (t : Nat) :
    Lower (run (row p e n) t) (west n) (4+t) := by
  let y := Line.board p (pad e)
  have h := Line.mounted p (pad e)
  have r : Lower (run y t) (-164) (4+t) := by
    by_cases f : t<17
    · exact (h.boot.1.1 t f).1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt f)
    have z : Start (run y 17) ((ports p).1,false) := by rw [←l];exact h.1.start
    have r : Lower (run (run y 17) k) 0 (4+k) := by
      clear f
      induction k with
      | zero => exact z.1
      | succ i ih =>
        rw [←Nat.add_assoc]
        exact ih.next (z.silent i).2
    have u := Line.reach r 4
    rw [run_add]
    exact u.phase (by omega)
  intro i
  rw [row,Line.encoded,nearRun,near,
      show -Line.distance (n+1)+(west n-↑i)= -164-↑i by unfold Line.distance west;omega]
  exact r i

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
