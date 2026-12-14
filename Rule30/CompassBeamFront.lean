import Rule30.CompassShuttleMemory

/-!
An actual front in the unedited row. A translated pair of sites
at separation 143 agrees until the front arrives. Its first
mismatch gives an ordinary-tick event. No auxiliary bits are added.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open HeadPilot (q live seed)
open Ruler (frame)

def copy (x : Row) : Row := fun i => x (i+143)
def Front (x : Row) (r : Int) := Rightmost x (copy x) r

theorem seedFront : Front seed 6 := by
  refine ⟨by decide,?_⟩
  intro i hi
  exact (HeadPilot.cycle i (by omega)).symm

theorem translated (x : Row) (t : Nat) : run (copy x) t=copy (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [step,copy,show i-1+143=i+143-1 by omega,
      show i+1+143=i+143+1 by omega]

theorem moves {x : Row} {r : Int} (h : Front x r) (t : Nat) :
    Front (run x t) (r+t) := by
  rw [Front,←translated]
  exact Rightmost.after h t

theorem present (s : Nat) : Front (live s) 6 := by
  have p := moves seedFront (32*s+1)
  constructor
  · rw [copy,live,frame,frame,show (6:Int)+143+↑(32*s+1:Nat)=6+↑(32*s+1:Nat)+143 by omega]
    exact p.1
  intro i hi
  rw [copy,live,frame,frame,show i+143+↑(32*s+1:Nat)=i+↑(32*s+1:Nat)+143 by omega]
  exact p.2 _ (by omega)

def trigger (x : Row) (r : Int) := x r ^^ x (r+143)

def First (x : Row) (r : Int) (t : Nat) : Prop :=
  trigger (run x t) r=true ∧ ∀ u, u<t → trigger (run x u) r=false

theorem first {x : Row} {r : Int} (h : Front x r) (t : Nat) : First x (r+t) t := by
  constructor
  · have z : run x t (r+t)≠run x t (r+t+143) := (moves h t).1
    rw [trigger,Bool.eq_not_of_ne z]
    simp
  intro u hu
  have e := (moves h u).2 (r+t) (by omega)
  rw [copy] at e
  rw [trigger,e,Bool.xor_self]

theorem unique {x : Row} {r : Int} {t u : Nat} (a : First x r t) (b : First x r u) :
    t=u := by
  by_cases v : t<u
  · have := b.2 t v;rw [a.1] at this;contradiction
  by_cases v : u<t
  · have := a.2 u v;rw [b.1] at this;contradiction
  omega

end Rule30.Rotor.Front.Pair.Compass.Beam
