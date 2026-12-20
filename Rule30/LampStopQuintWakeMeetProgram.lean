import Rule30.LampStopQuintWakeMeetJoin
import Rule30.LampStopQuintWakeActMajority

/-!
Two independently encoded instructions, two literal input bits
and a fixed two-cell readout. The second instruction acts on the
retained input and computed first answer. The same delayed stage
also accepts a majority computed from three literal inputs.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open Act (Op eval)
variable {g f : Op} {k : Nat}

def source (m : Nat) (f : Op) := Act.Full.load (m+39) f
def board (m k : Nat) (f g : Op) (b c : Bool) :=
  place k (install m (plate g) (source m f b c))
def arrival (m k : Nat) := finish m+180*k+4
def pin (m k : Nat) := shift k+origin m

theorem generated (h : 114≤m) (f : Op) (b c : Bool) :
    Generated (source m f b c) m b (Act.Full.out f b c) := by
  refine ⟨h,?_,?_⟩
  · intro j l
    rw [source,Act.Full.load,if_neg (by unfold origin at l;omega)]
  have z := Act.Full.fire (Act.Full.installed (m+39) f b c)
  rw [show (60:Int)*↑(m+39:Nat)-2280=start m by unfold start;omega] at z
  exact z

theorem ready (h : 114≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k) :
    Ready (board m k f g b c) (finish m) k (first g b) (second g b (eval f b c)) := by
  have w := (generated h f b c).port g l
  rw [Act.Full.low] at w
  exact w

theorem program (h : 114≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k) :
    Beat.Meter.First (board m k f g b c) (arrival m k) ∧
    run (board m k f g b c) (arrival m k+2) 64=eval g b (eval f b c) := by
  obtain ⟨q,e⟩ := (ready h f g b c l).read
  rw [arrival,show finish m+180*k+4+2=finish m+180*k+6 by omega]
  exact ⟨q,e.trans (output _ _ _)⟩

theorem literals (m k : Nat) (f g : Op) (b c : Bool) :
    let z := board m k f g b c
    z (pin m k+9)=b ∧ z (pin m k+20)=c ∧
    ∀j,j≠pin m k+9 → j≠pin m k+20 → z j=board m k f g false false j := by
  obtain ⟨u,v,w⟩ := Act.Full.literals (m+39) f b c
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [board,place,pin,install,load,plan,if_neg (by unfold origin;omega),source,origin,
      show shift k+60*↑(m+39:Nat)+9-shift k=60*↑(m+39:Nat)+(9:Int) by omega]
    exact u
  · rw [board,place,pin,install,load,plan,if_neg (by unfold origin;omega),source,origin,
      show shift k+60*↑(m+39:Nat)+20-shift k=60*↑(m+39:Nat)+(20:Int) by omega]
    exact v
  intro j p q
  unfold pin origin at p q
  rw [board,board,place,place,install,install,load,load,plan,plan,source]
  by_cases l : 0≤j-shift k
  · have z := w (j-shift k).toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg l] at z
    rw [z]
  split
  · rfl
  rw [Act.Full.load,Act.Full.load,if_neg (by omega),if_neg (by omega)]

theorem exterior (h : 114≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k)
    (p : j≤0 ∨ pin m k+1100≤j) : board m k f g b c j=stock 0 j := by
  rcases p with p|p
  · exact (ready h f g b c l).common p
  unfold pin origin at p
  rw [board,place,install,load,plan,if_neg (by omega),source,Act.Full.load,
    if_neg (by omega),stock,stock]
  congr 1;unfold shift;omega

theorem majority (h : 114≤m) (b c d : Bool) :
    Generated (Act.Majority.load (m+39) b c d) m b (Act.Majority.out b c d) := by
  refine ⟨h,?_,?_⟩
  · intro j l
    rw [Act.Majority.load,if_neg (by unfold origin at l;omega)]
  have z := Act.Majority.fire (Act.Majority.installed (m+39) b c d)
  rw [show (60:Int)*↑(m+39:Nat)-2280=start m by unfold start;omega] at z
  exact z

theorem afterMajority (h : 114≤m) (g : Op) (b c d : Bool) (l : 5*finish m+16≤60*k) :
    let x := place k (install m (plate g) (Act.Majority.load (m+39) b c d))
    Beat.Meter.First x (arrival m k) ∧
    run x (arrival m k+2) 64=eval g b ((b && c) || (b && d) || (c && d)) := by
  have w := ((majority h b c d).port g l).read
  rw [output,Act.Majority.low] at w
  rw [arrival,show finish m+180*k+4+2=finish m+180*k+6 by omega]
  exact w

end Rule30.LampStop.Quint.Wake.Meet
