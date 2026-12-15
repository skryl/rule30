import Rule30.ForwardEdgeGuide

/-!
A parked marker stores its last contact and a three-way finite
mode. The mode describes the alignment of its clearance pulse
train. A pop alone preserves the contact and mode, while each
written bit will require a new contact three ranks deeper.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data budget panel)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk level scale date AtLevel)
open ForwardLocal (now rate within total)

structure Edge where
  port : Port
  mode : Option Bool

def factor : Option Bool → Nat
  | none => 14
  | some false => 6
  | some true => 10

def rise : Option Bool → Nat
  | none => 2
  | some false => 4
  | some true => 3

def Track (p : Program) (O : Nat) (z : Edge) (n : Nat) (w : Word) :=
  At p O z.port (level n w+1) (factor z.mode*scale n w)

variable {p : Program} {O n : Nat} {z : Edge} {w : Word} {b : Bool} {x : Desk}

theorem Track.position (h : Track p O z n w) :
    ray z.port=(panel p).tap (level n w+1) := At.position h

theorem Track.pop (h : Track p O z n (b::w)) : Track p O z (n+1) w := by
  unfold Track scale at h ⊢
  rw [ForwardBounce.level_pop] at h
  exact h

theorem Track.early (h : Track p O z n w) :
    z.port.pose.lag<2*budget (data p).length (scale n w) := by
  have i := At.early h
  rw [Nat.pow_succ,Nat.mul_comm _ 2,rate] at i
  exact i

theorem Track.before (h : Track p O z n w) (e : O+x.time=date n w) :
    z.port.pose.time≤x.time ∧ now (data p).length z.port.pose<now (data p).length x := by
  have i := At.date h
  have k := h.early
  have j := total (data p).length z.port.pose O
  have l := total (data p).length x O
  rw [ForwardBounce.date_stage] at e
  rw [i,rate] at j
  rw [e,ForwardDuet.times,rate] at l
  cases t : z.mode with
  | none => rw [t,factor] at i j;omega
  | some b => cases b <;> rw [t,factor] at i j <;> omega

theorem timing (mode : Option Bool) (j k : Nat) :
    factor mode*2^k+(2*(rise mode+j)+1)*2^(k+1)=(24+4*j)*2^k := by
  rw [Nat.pow_succ,Nat.mul_comm _ 2,←Nat.mul_assoc,←Nat.add_mul]
  congr 1
  cases mode with
  | none => simp [factor,rise];omega
  | some b => cases b <;> simp [factor,rise] <;> omega

theorem Track.signal (h : Track p O z n w) (j : Nat) :
    ∃ r, Signal (data p).length z.port (rise z.mode+j) r ∧
      budget (data p).length O+r=
        (24+4*j)*budget (data p).length (scale n w)+z.port.pose.lag := by
  obtain ⟨r,g,u⟩ := At.signal h (rise z.mode+j) (timing z.mode j (level n w))
  rw [rate] at u
  exact ⟨r,g,u⟩

def depart (v : Bool) := if v then 14 else 6

theorem Track.turn (h : Track p O z n w) (v : Bool) :
    ∃ r y, Turn (data p).length z.port (rise z.mode+depart v) r y ∧
      Track p O ⟨y,some v⟩ n (w++[v]) ∧
      budget (data p).length O+r=
        (24+4*depart v)*budget (data p).length (scale n w)+z.port.pose.lag := by
  have a : AtLevel ((24+4*depart v)*scale n w) (level n w+4) := by
    refine ⟨if v then 2 else 1,?_⟩
    rw [scale,Nat.pow_add,show 2^4=16 from rfl]
    cases v <;> simp [depart] <;> omega
  obtain ⟨r,y,g,u,e⟩ := At.turn h (rise z.mode+depart v)
    (timing z.mode (depart v) (level n w)) (by omega) a
  rw [rate] at e
  refine ⟨r,y,g,?_,e⟩
  simp only [Track,ForwardBounce.level_put,ForwardBounce.scale_put]
  have i : factor (some v)*(8*scale n w)=(24+4*depart v)*scale n w := by
    cases v <;> simp [depart,factor] <;> omega
  rw [i]
  exact u

end Rule30.ForwardEdge
