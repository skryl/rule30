import Rule30.ClockAlarmSky

/-!
As identity packets pass, the observation stays in the periodic
region until the last crossing. In the final packet the more
precise eight-cell check applies.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open Quad.Glider.Courier (Below)
open ClockSelector.Background (sky tile)
open Packet

def Train (x : Row) (j : Int) (b : Bool) :=
  Forward.Ready x j b (fun _ => 2)

variable {x : Row} {j : Int} {b : Bool}

theorem Train.advance (h : Train x j b) :
    Train (frame x 312) (j-456) b := by
  have f := Forward.next h
  rw [show Forward.act 2 b=b by cases b <;> decide] at f
  constructor
  · intro i hi
    rw [frame,show j-456+↑i+↑(312:Nat)=j-144+↑i by omega]
    exact f.reg i hi
  intro k i hi
  rw [frame,show Forward.reader.start (j-456) k+↑i+↑(312:Nat) =
      Forward.reader.start (j-144) k+↑i by
        unfold Machine.start
        rw [show Forward.reader.width=456 by rfl]
        omega]
  exact f.tape k i hi

theorem Train.first (h : Train x j b) : Has x (j-456) 460 (word b) := by
  have e := h.tape 0
  rw [show Forward.reader.start j 0=j-456 by
    unfold Machine.start; rw [show Forward.reader.width=456 by rfl];omega] at e
  have r : Has x (j-456+↑(456:Nat)) 4 (Forward.state b) := by
    rw [show j-456+↑(456:Nat)=j by omega]
    exact h.reg
  exact Has.append (n:=456) (m:=4) e r

theorem Train.lower (h : Train x j b) (a : j%456=0) : Below x (sky 0) j := by
  intro i hi
  let k := (j-i-1).toNat / 456
  let p := (i%456).toNat
  have z := h.tape k p (by change p<456;unfold p;omega)
  rw [show Forward.reader.start j k+↑p=i by
    unfold Machine.start
    rw [show Forward.reader.width=456 by rfl]
    unfold k p
    omega] at z
  exact z.symm


theorem safe {i : Int} (d : j+7 ≤ i) (quiet : ¬Hit x i) : Safe x j i := by
  intro y eq h
  apply quiet
  intro k hk
  rw [←eq _ (by omega)]
  exact h k hk

def Before (x : Row) (j : Int) (n : Nat) :=
  ∀ u<n, Port (frame x u) j = Port (sky u) j ∧ Safe (frame x u) j (j+↑(n-u))

theorem Train.single (h : Train x j b) (a : j%456=0) :
    Before x (j-456) 312 := by
  intro t ht
  rw [clock_port _ (show (j-456)%456=0 by omega)]
  exact last_packet h.first t ht

/-- Before the last crossing the detector lies in the unchanged
background. Short times admit a direct light-cone argument.
Later times use the effective pair at the packet boundary. -/
theorem Train.early (h : Train x j b) (a : j%456=0) {k u : Nat}
    (hk : 1≤k) (hu : u<312) :
    let v := j-456*↑(k+1:Nat)
    Port (frame x u) v = Port (sky u) v ∧
    Safe (frame x u) v (v+↑(312*(k+1)-u)) := by
  let v := j-456*↑(k+1:Nat)
  have lo : Below x (sky 0) (j-456) := fun i hi => h.lower a i (by omega)
  have quiet := idle lo
    (n:=312) (fun t l => (h.single a t l).1) u (by omega)
  constructor
  · rw [Port,Port,quiet v (by unfold v;omega),
      quiet (v+1) (by unfold v;omega)]
  apply safe (by omega)
  by_cases q : v+↑(312*(k+1)-u) < j-456
  · exact not_hit quiet q
  have cone : Below (frame x u) (sky u) (j-2*↑u) := by
    intro i hi
    rw [show sky u=frame (sky 0) u by rw [time_shift,Nat.zero_add], frame, frame]
    apply light_cone
    intro l _ hl
    exact h.lower a l (by omega)
  apply not_hit cone
  unfold v at q
  omega

theorem Train.carry (h : Train x j b) (a : j%456=0) (k : Nat) (hk : 1≤k) :
    Before x (j-456*↑k) (312*k) ∧ frame x (312*k) (j-456*↑k) = b := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    have on := h.advance
    by_cases z : k=0
    · subst k
      have f := Forward.read on
      simpa using And.intro (h.single a) f
    have q := ih on (by omega) (by omega)
    have addr : j-456*↑(k+1:Nat) = j-456-456*↑k := by omega
    constructor
    · intro t lt
      by_cases s : t<312
      · exact h.early a (by omega) s
      have g := q.1 (t-312) (by omega)
      rw [← Ruler.add,show 312+(t-312)=t by omega,
          show 312*k-(t-312)=312*(k+1)-t by omega] at g
      have eq : sky (t-312)=sky t := by
        rw [← period (t-312) 312 (by decide), show t-312+312=t by omega]
      rw [eq,←addr] at g
      exact g
    rw [show 312*(k+1)=312+312*k by omega,Ruler.add,addr]
    exact q.2

end Rule30.ClockAlarm
