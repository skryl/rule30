import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderRoute

/-!
One arithmetic round in the moving register pair. Every sum digit
is a raw cell. The nonzero flag accumulates these actual digits while
they also select subsequent writes. Address j can be the site reached
by a preceding route.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 6100
set_option maxHeartbeats 2600000

def value (x : Row) (t : Nat) (j : Int) : Nat → Nat
  | 0 => 0
  | n+1 => (ray x t (j+4)).toNat+2*value x (t+6) j n

def sum (w : Word) (c : Bool) := total w c%2^w.length
def nz (w : Word) (c : Bool) := decide (sum w c≠0)

variable {x : Row} {j : Int} {l : List Op} {w : Word} {t : Nat} {b h c : Bool}

theorem small (x : Row) (t : Nat) (j : Int) (n : Nat) : value x t j n<2^n := by
  induction n generalizing t with
  | zero => simp [value]
  | succ n ih =>
    have p : (ray x t (j+4)).toNat≤1 := by cases ray x t (j+4)<;>decide
    have z := ih (t+6)
    rw [value,Nat.pow_succ]
    omega

theorem Cursor.sum (g : Cursor x t j (short w++l) (entry (now w c) h)) (ne : w≠[]) :
    total w c=value x t j w.length+2^w.length*(final c w).toNat ∧
    Cursor x (t+6*w.length) j l (entry false (h || decide (value x t j w.length≠0))) := by
  induction w generalizing t h c with
  | nil => exact absurd rfl ne
  | cons p w ih =>
    rw [List.length_cons,value,arithmetic,final]
    rw [short,now] at g
    rw [g.raw.1]
    by_cases e : w=[]
    · subst w
      rw [if_pos rfl] at g
      have z := Cursor.exec (f:=(false,false)) g
      constructor
      · simp [total,first,second,number,final,value]
      rw [nonzero,List.length_nil,value]
      simpa [atBit] using z
    rw [if_neg e,List.append_assoc] at g
    have f := g.exec
    rw [command] at f
    obtain ⟨a,d⟩ := ih f e
    rw [a,nonzero,←Bool.or_assoc,show t+6*(w.length+1)=t+6+6*w.length by omega]
    refine ⟨?_,d⟩
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_comm (2^w.length) 2,Nat.mul_assoc 2 (2^w.length)]
    omega

theorem Cursor.round (g : Cursor x t j (short w++l) (entry (now w c) false)) (ne : w≠[]) :
    value x t j w.length=Joint.sum w c ∧
    Cursor x (t+6*w.length) j l (entry false (nz w c)) := by
  obtain ⟨a,r⟩ := g.sum ne
  have z : Joint.sum w c=value x t j w.length := by
    rw [Joint.sum,a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small ..)]
  rw [Bool.false_or,←z] at r
  exact ⟨z.symm,r⟩

def polarity (w : Word) (d : Bool) := now w d

theorem nextMode (w : Word) (h d : Bool) : (h ^^ polarity w d)=now w (h ^^ d) := by
  cases w with
  | nil => rfl
  | cons p w =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> cases h <;> cases d <;> rfl

theorem Cursor.start (g : Cursor x t j (Joint.route (polarity w b) (short w++l)) (entry false h))
    (ne : w≠[]) :
    ray x (t+9) (j+10)=now w (h ^^ b) ∧
    ray x (t+9) (j+14)=false ∧
    value x (t+9) (j+6) w.length=Joint.sum w (h ^^ b) ∧
    Cursor x (t+9+6*w.length) (j+6) l (entry false (nz w (h ^^ b))) := by
  have a := g.route
  rw [nextMode] at a
  have p := a.raw
  rw [show j+6+4=j+10 by omega,show j+6+8=j+14 by omega] at p
  exact ⟨p.1,p.2,a.round ne⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
