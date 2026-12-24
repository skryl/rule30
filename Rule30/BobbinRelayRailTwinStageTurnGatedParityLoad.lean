import Rule30.BobbinRelayRailTwinStageTurnGatedParityRepair

/-!
A single fixed receiver follows the literal commands. Rays closer to the blank edge
are unchanged for all time, so the physical terminal receives the actual result.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def cut (k : Nat) := 22+1958*k
def source (b : Bool) (f : Program) (k : Nat) := Rec.concat (input b f) (cut k) raw
def initial (b : Bool) (f : Program) (k : Nat) := RingScan.row (source b f k)
def result (b : Bool) (f : Program) (k : Nat) := stateAt ⟨0,b⟩ f k
def count (b : Bool) (f : Program) (k : Nat) := 91*k+(result b f k).i
def time (r : Nat) := 4+15*r
def date (r : Nat) := 4+30*(r/2)+33
def address (k r : Nat) : Int := ↑(date r)-↑(cut k)-43

variable {b : Bool} {f : Program} {j n k : Nat} {x y : Tape}

theorem inside (b : Bool) (f : Program) (k : Nat) :
    ∀i<cut k,source b f k i=input b f i := by
  intro i h
  rw [source,Rec.concat,if_pos h]

theorem data (b : Bool) (f : Program) (k : Nat) : source b f k 2=b := by
  rw [inside _ _ _ _ (by unfold cut;omega),bitAt]

theorem pairs (b : Bool) (f : Program) (k j i : Nat) (t : j<k) (l : i<1958) :
    source b f k (22+1958*j+i)=
      if i=156 ∨ i=157 then (f j).c else
      if i=1135 ∨ i=1136 then (f j).d else word ⟨false,false⟩ i := by
  rw [inside _ _ _ _ (by unfold cut;omega),wires b f j i l]

theorem exteriors (b : Bool) (f : Program) (k : Nat) :
    (∀z : Int, z>0 → initial b f k z=false) ∧
    (∀z : Int, z≤-↑(cut k)-51 → initial b f k z=decide (z%2=0)) := by
  refine ⟨blank _,?_⟩
  intro z h
  rw [initial,RingScan.row,if_neg (by omega),source,Rec.concat,if_neg (by omega),raw,
    padded,if_neg (by omega),stripe]
  simp only [Bool.toNat_false]
  unfold cut at *
  by_cases e : z%2=0
  · rw [decide_eq_true e,decide_eq_true (by omega)]
  rw [decide_eq_false e,decide_eq_false (by omega)]

theorem reads (h : ∀q<n,x q=y q) (k : Nat) : trace x n k=trace y n k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Profile.trace,Profile.trace,RingScan.before h,ih (same_prefix h)]

theorem port (l : Legal ⟨0,b⟩ f k) :
    Primed (steps (source b f k) 4) (cut k) pulse (15*count b f k)
      (lead (result b f k).b) := by
  have h := ((placed b f).loop l).1
  have eq := through (inside b f k) 4
  refine ⟨h.length, (reads eq 4).trans h.incoming,
    (reads (through eq _) _).trans h.train,?_⟩
  exact (reads (through (through eq _) _) _).trans h.mark

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
