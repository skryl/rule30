import Rule30.WatchHeadCanalSquareWord

/-! Count the emitted U, including all intervening inert frames.
A damaged grid gives equal arms after the first full source pass. -/
namespace Rule30.SparseTag.Square
open Tide.Duplex.Challenge (batch)
open Octet (hole neutral)
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

def Emits (w : Bits) (n : Nat) := Sweep 0 w 0 (stream (Depth.group n)) False

theorem Emits.cat {x y : Bits} {i j : Nat} (a : Emits x i) (b : Emits y j) :
    Emits (x++y) (i+j) := by
  rw [Emits,Depth.add,stream_append]
  exact (Sweep.join a b).iff (by simp)

theorem Emits.repeat {x : Bits} {i : Nat} (a : Emits x i) (k : Nat) :
    Emits (copies x k) (k*i) := by
  induction k with
  | zero => rw [Nat.zero_mul];exact idle 0
  | succ k ih =>
    rw [copies,Nat.succ_mul,Nat.add_comm]
    exact a.cat ih

theorem packWrites {x : Bits} {i : Nat} (a : Emits x i) (n : Nat) :
    Emits (pack n x) (side n*i) := by
  have f (z : Bool) : Emits (hole z) 0 := neutral z
  have e := ((f true).repeat (side n)).cat
    ((a.repeat (side n)).cat ((f false).repeat (side n)))
  simpa [pack] using e

variable (n i : Nat) (z : Bool)

theorem writers : Emits (writer n) (side n) := by
  have g : Emits (frame (some true)) 1 := written (some true)
  simpa [writer] using packWrites g n

theorem dormant : Emits (silent n z) 0 := by
  have g : Emits (hole z) 0 := neutral z
  simpa [silent] using packWrites g n

theorem base : Emits (wall n) 0 :=
  by simpa [wall] using (dormant n false).repeat (side n)

theorem fullWrites : Emits (full n) (2*area n) :=
  by simpa [full,area,Nat.mul_assoc] using
    ((writers n).repeat (2*side n)).cat (base n)

theorem shortWrites : Emits (short n z) (area n) :=
  by simpa [short,area] using ((writers n).repeat (side n)).cat
      (((dormant n z).repeat (side n)).cat (base n))

theorem gridWrites : Emits (grid n i) (i*(2*area n)) := (fullWrites n).repeat _

theorem extraWrites : Emits (reserve n) (4*volume n) :=
  by simpa [reserve,volume,Nat.mul_assoc] using ((writers n).repeat (4*area n))

theorem cutWrites : Emits (cut n z) (area n) :=
  by simpa [cut,area] using ((dormant n z).repeat (4*area n-side n)).cat
      ((writers n).repeat (side n))

theorem more : Emits (raised n) (3*armSize n) := by
  have a := (gridWrites n (side n)).cat (extraWrites n)
  rw [Nat.mul_left_comm (side n),Nat.mul_comm (side n),←volume,
      show 2*volume n+4*volume n=3*armSize n by unfold armSize;omega] at a
  exact a

theorem less (h : i≤n) : Emits (lowered n i z) (armSize n) := by
  have g := (gridWrites n i).cat
    ((shortWrites n z).cat ((gridWrites n (n-i)).cat (cutWrites n z)))
  have a : i*(2*area n)+(n-i)*(2*area n)+2*area n=armSize n := by
    rw [←Nat.add_mul,Nat.add_sub_of_le h,←Nat.succ_mul,Nat.mul_left_comm,
      show n.succ=side n from rfl,Nat.mul_comm (side n)]
    rfl
  rw [←a,show i*(2*area n)+(n-i)*(2*area n)+2*area n=
      i*(2*area n)+(area n+((n-i)*(2*area n)+area n)) by omega]
  exact g

theorem closed {w : Bits} {u : Nat} (a : Emits w u) :
    Sweep 0 (w++tail n) 0 (stream (Depth.line u (armSize n) false)) False := by
  have t : Sweep 0 (tail n) 0 (stream ([some false]++Depth.arm (armSize n) true)) False := by
    have z := load ([some false]++Depth.arm (armSize n) true)
    simp only [inputs,Depth.arm,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at z
    exact z
  have r := Sweep.join a t
  rw [←stream_append,←List.append_assoc] at r
  exact r.iff (by simp)

theorem cancellation (h : i≤n) :
    Sweep 0 (defect n i z) 0 (stream (Depth.line (armSize n) (armSize n) false)) False :=
  closed n (less n i z h)

theorem never (h : i≤n) : ¬Reaches (CTS.initial program (defect n i z)) := by
  have e : ¬Reaches (CTS.initial program (Depth.raw (armSize n) (armSize n) false)) := by
    rw [Depth.source];simp
  change ¬Reaches (atPhase 0 (inputs (Depth.line (armSize n) (armSize n) false))) at e
  rw [(load _).whole] at e
  change ¬Reaches (atPhase 0 (defect n i z))
  rwa [(cancellation n i z h).whole]

theorem live (h : i≤n) (j : Nat) :
    ¬CTS.halted (state program (defect n i z) j) := by
  have g := Walk.pass (cancellation n i z h)
  rw [width n i z h] at g
  by_cases a : j<size n
  · apply g.live _ _ a
    change stream (Depth.line (armSize n) (armSize n) false)≠[]
    intro e
    have p := lineSize (Depth.line (armSize n) (armSize n) false)
    rw [e,List.length_nil,Depth.line,Depth.arm,Depth.arm] at p
    simp only [List.length_append,List.length_cons,List.length_nil,Depth.count] at p
    omega
  rw [state,show j=size n+(j-size n) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (At (atPhase 0 (defect n i z)) (size n)) _)
  rw [g.1]
  have d := Depth.perpetual (armSize n) (Depth.size (armSize n) (armSize n)+(j-size n))
  rw [state,Focus.Path.plus] at d
  change ¬CTS.halted (At (At (CTS.initial program (Depth.raw (armSize n) (armSize n) false)) (Depth.size (armSize n) (armSize n))) _) at d
  rw [(Depth.initial (armSize n) false).1] at d
  exact d

end Rule30.SparseTag.Square
