import Rule30.HiddenFollowPhaseBridge

/-!
The generated state interacts with a fresh, independently installed
bit F. The result contributes one extra period precisely when both
bits are high. The resulting pulse can traverse an arbitrary number
of further two-input records.
-/
namespace Rule30.HiddenFollow.Phase.Bridge
open HiddenTile HiddenTile.Relay
open Loop.Refire (East)
open Ruler (frame)

def head (f : Bool) := [!f,f,false,false]
def commands (f : Bool) (u : List (Bool × Bool)) := head f++compile u

theorem multiply : ∀ e f, distance (head f)=3705 ∧
    finish (enter e) (head f)=State.low ∧
    12*e.toNat+elapsed (enter e) (head f)=2804+34*(e && f).toNat := by
  decide +kernel

theorem measure (e f : Bool) (u : List (Bool × Bool)) :
    distance (commands f u)=3705+5736*u.length ∧
    (commands f u).length=4+6*u.length ∧
    finish (enter e) (commands f u)=State.low ∧
    12*e.toNat+elapsed (enter e) (commands f u)+34*dot u=
      2804+34*(e && f).toNat+4342*u.length := by
  obtain ⟨w,l,t⟩ := multiply e f
  obtain ⟨x,y,z,g⟩ := total u
  rw [commands,distance_append,w,x,List.length_append,y,finish_append,elapsed_append,l,z]
  exact ⟨rfl,rfl,rfl,by omega⟩

variable {x : Row} {j : Int} {p t : Nat} {v : List Bool}
variable {a b c e f : Bool} {u : List (Bool × Bool)}

theorem evaluate (h : Arrival x j p (enter e) (t+12*e.toNat))
    (r : Cold x j p (commands f u)) :
    ∃ n : Nat, n+34*dot u=t+2804+34*(e && f).toNat+4342*u.length ∧
      Arrival x (j-3705-5736*↑u.length) (p+52+78*u.length) State.low n := by
  obtain ⟨w,l,z,g⟩ := measure e f u
  have k := h.go r
  rw [z,w,l,show j-↑(3705+5736*u.length:Nat)=j-3705-5736*↑u.length by omega,
    show p+13*(4+6*u.length)=p+52+78*u.length by omega] at k
  exact ⟨_,by omega,k⟩

theorem product (h : East x (-1737) (word a b c)) (r : Cold x (-1737) 3 (commands f u)) :
    run x 155 0=(a || b) ∧ run x 375 0=(run x 155 0 && c) ∧
    ∃ t : Nat, t+34*dot u=4213+34*(run x 375 0 && f).toNat+4342*u.length ∧
      Arrival x (-5442-5736*↑u.length) (55+78*u.length) State.low t := by
  obtain ⟨g,k⟩ := Loop.Refire.Station.station (upper h)
  refine ⟨g,k,?_⟩
  rw [k,g]
  exact evaluate (launch h) r

private theorem translate (r : Cold x j p v) (k : Int) :
    Cold (fun i => x (i-k)) (j+k) p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [Cold] at r ⊢
    rw [show j+k-↑(span b)=j-↑(span b)+k by omega]
    refine ⟨fun i l => ?_,ih r.2⟩
    dsimp only
    rw [show j-↑(span b)+k+↑i-k=j-↑(span b)+↑i by omega]
    exact r.1 i l

theorem intact (h : East x (-1737) (word a b c)) (r : Cold x (-1737) 3 v) (d : Bool) :
    Cold (put (run x 155) 0 d) (-1582) 158 v := by
  have w := r.wait (t:=155) (fun i l => (launch h).1 i (by omega))
  apply (translate w 155).congr
  intro i l
  rw [frame,put,if_neg (by omega),show i-155+↑(155:Nat)=i by omega]

/-- A one-cell diagnostic. The same F and all remaining records
stay in place. Only the earlier answer at site zero is assigned. -/
theorem causal (h : East x (-1737) (word a b c)) (r : Cold x (-1737) 3 (commands f u))
    (d : Bool) :
    let y := put (run x 155) 0 d
    run y 220 0=(d && c) ∧
    ∃ t : Nat, t+34*dot u=4058+34*((d && c) && f).toNat+4342*u.length ∧
      Arrival y (-5287-5736*↑u.length) (210+78*u.length) State.low t :=
  ⟨(Loop.Refire.Station.causal (upper h) d).1,evaluate (assign h d) (intact h r d)⟩

end Rule30.HiddenFollow.Phase.Bridge
