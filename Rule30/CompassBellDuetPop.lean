import Rule30.CompassBellDuetPhase

/-!
Starting just after a qualified launch, take fresh strict blank
records and stop on the next qualifying pair. The second record
of that pair is the delayed launch of the surviving tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open HeadPilot (q live)
open Plan (Target)
open Pulse (Word)
open Ring.Peak (level crest higher record_iff gap)
open Crest (Fetch Ready)

def Pop (x : Row) (b : Option Bool) (y : Row) :=
  ∃ d g, Fetch x 0 d b g ∧ y=q.after x d

def travel (p : Target) (j : Nat) (b : Bool) (w : Word) :=
  skip p j b w-unit j+unit (j+1)

theorem init (p : Target) (z : Nat) (w : Word) :
    q.after ((code p z).row w) 1=delayed p z 0 w := by
  rw [encoded,row,Ring.advance,delayed]
  rfl

theorem space (p : Target) (j : Nat) (b : Bool) (w : Word) : 64≤travel p j b w := by
  have a := positive j
  rw [travel,stepUnit]
  omega

theorem arrival (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    Ready p z (launch p z j (b::w)+unit j) 0 (skip p j b w-unit j) (j+1) w := by
  let s := launch p z j (b::w)
  let t := skip p j b w-unit j
  have u := positive j
  have a : 0<s := Nat.mul_pos u (Nat.succ_pos _)
  have bnd : unit j≤skip p j b w :=
    Nat.le_mul_of_pos_right _ (small p j b w.head?).1
  have e : s+unit j+t=launch p z (j+1) w := by
    rw [Nat.add_assoc,show unit j+t=skip p j b w by unfold t;omega]
    exact endpoint ..
  have l : t<unit (j+1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le ..) (range p j b w).2
  have pos : 0<s+unit j := by omega
  have start : crest (live s) (unit j) := by
    have f := Ring.Peak.following a (t:=0) (fun _ h => absurd h (Nat.not_lt_zero _))
    rw [Nat.zero_add,Nat.add_zero,gap,Crest.height] at f
    exact f.last
  have low := (higher a).mp (start 0 u)
  rw [Nat.add_zero,Crest.height] at low
  have last : crest (live (s+unit j)) t := by
    apply (record_iff pos).mpr
    rw [gap,e,Crest.height]
    exact l
  refine ⟨pos,e,l,Nat.zero_le _,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
  intro i _ hi r
  have lower : 6*j<level (s+unit j+i) := by
    cases i with
    | zero => exact low
    | succ i =>
      have y := (higher pos).mp (r 0 (Nat.succ_pos _))
      rw [Nat.add_zero] at y
      exact Nat.lt_trans low y
  have high := (higher pos).mp (last i hi)
  rw [e,Crest.height] at high
  intro d
  change 6∣level (s+unit j+i) at d
  omega

theorem landed (p : Target) (z j : Nat) (b : Bool) (w : Word) :
    q.after (delayed p z j (b::w)) (travel p j b w)=delayed p z (j+1) w := by
  rw [delayed,Ring.advance,travel,←Nat.add_assoc,(arrival p z j b w).base,delayed]

theorem pop (p : Target) (z j : Nat) (b : Bool) (w : Word) (h : Option Bool) (y : Row) :
    Pop (delayed p z j (b::w)) h y ↔ h=w.head? ∧ y=delayed p z (j+1) w := by
  have a : Fetch (delayed p z j (b::w)) 0 (travel p j b w) w.head?
      (armed p (j+1) && decide (w.head?=some true)) := (arrival p z j b w).load
  constructor
  · rintro ⟨d,g,f,rfl⟩
    obtain ⟨rfl,rfl,_⟩ := a.unique f
    exact ⟨rfl,landed ..⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,a,(landed ..).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
