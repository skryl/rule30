import Rule30.ForwardLoomMirrorScale
import Rule30.HiddenTileElmTiming

/-! The comparison site is the input of an arbitrarily long chain
of physical Queue writers. Every writer passes on its generated head. -/
namespace Rule30.ForwardLoom.Mirror
open HiddenTile
open Ash (period)

def menu : Oak.Menu := fun _ => ⟨false,true⟩
def stock (n : Nat) := Elm.base menu n 0
def field (n : Nat) (vs : List Test) := seed (stock n) vs
def stage (n : Nat) (vs : List Test) := run (field n vs) (cutoff vs.length)
def rack (n : Nat) (vs : List Test) (k : Nat) := Oak.tape (stage n vs) k
def atTime (n q : Nat) := cutoff q + Elm.finish n

theorem identity (k : Nat) (b : Bool) : (menu k).use b=b := by
  cases b <;> rfl

theorem same (b : Bool) (i : Nat) : Oak.state menu b i=b := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Oak.state,identity,ih]

theorem drop (b : Bool) (k i : Nat) (l : k<i) : Oak.updated menu b k i=false := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Oak.updated]
    split
    · rfl
    rw [identity,ih (by omega)]

variable {n k : Nat} {vs : List Test}

theorem prepare (n : Nat) (h : vs.length≤count vs) :
    Elm.Loaded menu n 0 (stage n vs) := restore (stock n) vs h

theorem control (n : Nat) (h : vs.length≤count vs) : stage n vs 0=high vs :=
  read (stock n) vs h

theorem relay (h : vs.length≤count vs) (l : k≤n) :
    Spruce.Window (rack n vs k) (high vs) ∧
    (Cedar.occupied (rack n vs k) ↔ high vs=true) := by
  have g := (prepare n h).window l
  rw [same,control n h] at g
  exact ⟨g,(Cedar.transcript g 0).2.2.2.2.2⟩

theorem cells (h : vs.length≤count vs) (l : k≤n) :
    run (field n vs) (cutoff vs.length+(period*k+8642)) (-7958)=high vs ∧
    run (field n vs) (cutoff vs.length+(period*k+8740)) (-7865)=high vs := by
  have z := Oak.positions (stage n vs) k
  have g := (relay h l).1
  rw [run_add _ (cutoff vs.length),run_add _ (cutoff vs.length)]
  unfold stage at z
  unfold rack at g
  exact ⟨z.1.symm.trans g.firstBit,z.2.symm.trans g.lastBit⟩

theorem output (n : Nat) (h : vs.length≤count vs) :
    Elm.Output (run (field n vs)) (atTime n vs.length) (high vs) := by
  have g := (prepare n h).output
  rw [same,control n h] at g
  rw [Elm.Output,atTime,run_add]
  exact g

theorem long (n q : Nat) : 101≤atTime n q := by
  unfold atTime cutoff
  omega

def Report (r : Nat → Row) (t : Nat) (b : Bool) :=
  Elm.reports r b ∧ (b=true → Elm.First r t)

theorem report {r : Nat → Row} {t : Nat} {b : Bool} (a : 101≤t)
    (g : Elm.Station r t b) : Report (Elm.look r t) t b := by
  refine ⟨⟨g.breaks a,g.detect,?_⟩,?_⟩
  · rintro rfl
    exact g.cold
  rintro rfl
  exact g.first

end Rule30.ForwardLoom.Mirror
