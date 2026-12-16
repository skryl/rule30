import Rule30.PentaFoldLow

/-! Autonomous hybrid evolution. The data row is Rule 30 with one
possible OR contact per block. Auxiliary rows shift and copy. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

abbrev Rack (T : Nat) := Fin T → Fin 3 → Row

structure Stage (T : Nat) where
  data : Row
  cue : Rail.Trace
  rack : Rack T

def marker (l : Line) (z : Rail.Trace) : Rail.Trace := fun i =>
  (Rail.next l false (z i)).or (Rail.next l true (z (i+1)))

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

def tape (i : Int) : Bool :=
  let m := (-1-i).toNat/18
  if i=Lab.site m then prefixBit p S s (m/ticks p S) (m%ticks p S) else false

def choose (z : Rail.Trace) (r : Rack (ticks p S)) (i : Int) : Bool :=
  match z i with
  | none => false
  | some (w,u) =>
    if h : w<ticks p S then
      decide (u=0) && combine p S w (tape p S s i) (fun a => r ⟨w,h⟩ a (i+1))
    else false

def begin (T : Nat) : Stage T :=
  ⟨Cord.seed [] [],Rail.spot (-1) (0,0),fun _ _ _ => false⟩

def advance (a : Stage (ticks p S)) : Stage (ticks p S) :=
  let z := marker (Lab.route p S) a.cue
  let r : Rack (ticks p S) :=
    fun w i => relay (arc p S s w.val i.val) a.cue a.data (a.rack w i)
  ⟨fun i => choose p S s z r i || step a.data i,z,r⟩

def frame : Nat → Stage (ticks p S)
  | 0 => begin _
  | t+1 => advance p S s (frame t)

def model (t : Nat) : Stage (ticks p S) :=
  ⟨ideal p S s t,Rail.cue (Lab.route p S) t,
    fun w i => wire (arc p S s w.val i.val) (ideal p S s) t⟩

theorem finiteTape (i : Int)
    (e : -1<i ∨ i< -18*↑(ticks p S*(Tern.start s).length)) :
    tape p S s i=false := by
  simp only [tape]
  split
  · rename_i h
    let m := (-1-i).toNat/18
    have f : ticks p S*(Tern.start s).length≤m := by
      unfold m;unfold Lab.site at h;omega
    have q := (Nat.le_div_iff_mul_le (by have := large p S;omega : 0<ticks p S)).mpr
      (show (Tern.start s).length*ticks p S≤m by rw [Nat.mul_comm];exact f)
    rw [prefixBit,dif_neg (Nat.not_lt_of_ge q)]
  rfl

theorem cell (m : Nat) :
    tape p S s (Lab.site m)=prefixBit p S s (m/ticks p S) (m%ticks p S) := by
  simp only [tape,show (-1-Lab.site m).toNat/18=m by unfold Lab.site;omega,if_true]

theorem markAt (m : Nat) :
    Rail.cue (Lab.route p S) (39*m) (Lab.site m)=some (m%ticks p S,0) := by
  rw [Rail.whereAt,Rail.spot,if_pos (by unfold Lab.site Rail.head;omega)]
  simp only [Rail.phase,show (39*m)/39=m by omega,show (39*m)%39=0 by omega]
  rfl

theorem dark (t : Nat) (i : Int) (e : t%39≠0 ∨ i≠Lab.site (t/39)) (r : Rack (ticks p S)) :
    choose p S s (Rail.cue (Lab.route p S) t) r i=false := by
  have h : i=Rail.head t → t%39≠0 := by
    unfold Rail.head
    unfold Lab.site at e;omega
  rw [choose,Rail.whereAt,Rail.spot]
  by_cases b : i=Rail.head t
  · simp [Rail.phase,b,h b]
  rw [if_neg b]

end Rule30.Penta.Slant.Difference.Input.Fold
