import Rule30.CompassBellApertureSevenSoundPortChorusSource

/-!
A real contact uses four stationary sites for the whole cycle. The
sites are selected by the actual launch, and generally differ across
launches. The sender is the ordinary Queue tap, shared with the parse.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Pulse (Word)
open ForwardLoom.Glass (change rightmost)

variable {x : Row} {q : Int} {c : Clock} {i n : Nat} {b : Bool} {v : Word}

def spot (c : Clock) (i n : Nat) := pivot c i+↑(c.P*n : Nat)

theorem transferred (h : West (c.row n) (pivot c i)) :
    West (run c.x (c.P*n)) (spot c i n) := by
  intro j l
  rw [h j l,Clock.row,Ruler.frame,spot]
  congr 1
  omega

theorem Local.bit (h : Local c i) (e : c.E+n=Queue.launch (address i) (b::v)) :
    run c.x (c.P*n) (spot c i n)=b :=
  h.head _ b v ((c.parsed e ..).mpr ⟨rfl,rfl⟩)

theorem Local.received (h : Local c i) (e : c.E+n=Queue.launch (address i) (target++v)) :
    West (run c.x (c.P*n)) (spot c i n) ∧ run c.x (c.P*n) (spot c i n)=true :=
  ⟨transferred (h.west _ v ((c.parsed e ..).mpr ⟨rfl,rfl⟩)),h.bit (b:=true)
      (v:=[true,false,false,true,true,false,false,true,true,false]++v) e⟩

theorem Local.trigger (h : Local c i) (e : c.E+n=Queue.launch (address i) (target++v)) :
    Report (run c.x (c.P*n)) (spot c i n) :=
  (report (h.received e).1).mpr (h.received e).2

/-- A diagnostic change at the tap preserves the entire preceding
cycle on the panel and restores the missing return bit. -/
theorem diagnosis (h : West x q) (a : x q=true) :
    Report x q ∧ Turns (change x q) q ∧
    panel (run (change x q) 13) q=beat 12 ∧ ¬Report (change x q) q := by
  have z : change x q q=false := by simp [change,a]
  have g : West (change x q) q := by
    intro j l
    rw [change,if_neg (by omega)]
    exact h j l
  refine ⟨(report h).mpr a,(pulse g).1,?_,fun u=>Bool.false_ne_true (z.symm.trans (necessary u))⟩
  rw [(pulse g).2,z]
  decide

def edited (c : Clock) (i r : Nat) :=
  change (run c.x r) (pivot c i+↑r)

/-- An earlier intervention on this same ray, even before the
letter reaches the front, must veto the report. -/
theorem earlier {r t : Nat} (l : r≤t) (a : run c.x t (pivot c i+↑t)=true) :
    ¬Report (run (edited c i r) (t-r)) (pivot c i+↑t) := by
  have g := (rightmost (run c.x r) (pivot c i+↑r)).after (t-r)
  rw [←run_add,Nat.add_sub_of_le l,show pivot c i+↑r+↑(t-r : Nat)=pivot c i+↑t by omega] at g
  exact fun u=>g.1 ((necessary u).trans a.symm)

theorem altered {r t : Nat} (l : r≤t) :
    Rightmost (fun z=>run (edited c i r) (t-r) (z+↑t)) (Ruler.frame c.x t) (pivot c i) := by
  have g := (rightmost (run c.x r) (pivot c i+↑r)).after (t-r)
  rw [←run_add,Nat.add_sub_of_le l,show pivot c i+↑r+↑(t-r : Nat)=pivot c i+↑t by omega] at g
  exact ⟨g.1,fun z h=>g.2 _ (by omega)⟩

theorem veto {r : Nat} (l : r≤c.P*n) (e : c.E+n=Queue.launch (address i) (true::v)) :
    ∀k w,c.parse (fun z=>run (edited c i r) (c.P*n-r) (z+↑(c.P*n : Nat))) k (true::w)=false :=
  Clock.erased e (altered l)

theorem destroyed {r j : Nat} (l : r≤c.P*n) (d : command i<j)
    (e : c.E+n=Queue.launch (3*j) v) :
    ∀k w,c.parse (fun z=>run (edited c i r) (c.P*n-r) (z+↑(c.P*n : Nat))) (3*k) w=false :=
  ForwardLoom.Glass.disrupt e d (Int.sub_le_self _ (by decide)) (Int.le_refl _) (altered l)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
