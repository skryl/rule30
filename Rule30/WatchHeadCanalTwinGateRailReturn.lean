import Rule30.WatchHeadCanalTwinGateRailFlip

/-! At the fixed site 430 an edit at either of the two samples
arrests the remote signal. On an endless input a single edit can
initiate a return on any lap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Meter.Thirteen
open Two (Data)
open Line (ports)
set_option Elab.async false

def change (x : Row) (t i : Nat) :=
  if i<t then run x i else run (flip (run x t) 451) (i-t)

theorem resume (x : Row) (t i : Nat) :
    change x t (t+i)=run (flip (run x t) 451) i := by
  rw [change,if_neg (by omega),Nat.add_sub_cancel_left]

theorem edited (x : Row) (t : Nat) : Line.Edited x (change x t) t 430 := by
  have e : change x t t=flip (run x t) 451 := resume x t 0
  refine ⟨fun i h => by rw [change,if_pos h],?_,?_,?_⟩
  · rw [e,flip,if_pos (by decide)]
  · intro j g;rw [e,flip,if_neg (by omega)]
  intro i;rw [resume,e]

variable {x e : Row} {p : Data} {t n k : Nat}

theorem rhythm (e : Row) (p : Data) (n t : Nat) (f : ∀i<k,¬hit (change (row p e n) t i) 0) :
    Lower (change (row p e n) t k) 0 (11+k) := by
  let x := row p e n
  have raw : Lower x 0 11 := by
    have r := Line.reach (low p e n) (20+13*n)
    rw [show west n-41*↑(20+13*n:Nat)=0 by unfold west;omega] at r
    exact r.phase (by omega)
  have same (i : Nat) (l : i≤t) (j : Int) (u : j≤0) : change x t i j=run x i j := by
    rcases Nat.lt_or_eq_of_le l with m|m
    · rw [(edited x t).1 _ m]
    rw [m,(edited x t).2.2.1 _ (by omega)]
  induction k with
  | zero =>
    intro i;rw [same 0 (by omega) _ (by omega)];exact raw i
  | succ i ih =>
    have r := (ih (fun j l => f j (by omega))).next (f i (by omega))
    rw [←Nat.add_assoc]
    by_cases m : i<t
    · intro j
      rw [same _ (by omega) _ (by omega)]
      rw [(edited x t).1 _ m] at r
      exact r j
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
    rw [Nat.add_assoc,resume]
    rw [resume] at r
    exact r

theorem canceled (e : Row) (n : Nat) (l : (ports p).2=true) (a : Bool) :
    ∀i,¬hit (change (row p e n) (instant n a) i) 0 := by
  let s := 2013+1677*n+13*(ports p).1.toNat
  let d := instant n a-s
  have f : instant n a=s+d := by
    unfold d s instant
    cases a <;> cases (ports p).1 <;> simp <;> omega
  have k : d=37 ∨ d=50 ∨ d=63 := by
    unfold d s instant
    cases a <;> cases (ports p).1 <;> simp <;> omega
  intro i
  by_cases u : i<instant n a
  · rw [change,if_pos u]
    have g := (Line.genuine p (pad e) (n+1)).2.1.2.1 l
    exact g.2.1.2 _ (by unfold instant at u;cases a <;> simp at u <;> omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  rw [resume,f,run_add]
  exact (fixedActive e n l).stops k 9 j

theorem opened (e : Row) (n : Nat) (l : (ports p).2=false) (u : t%13=9) :
    Pulse (change (row p e n) t (t+1369)) 0 ∧
      ∀i<t+1369,¬hit (change (row p e n) t i) 0 := by
  have z := injected ((fixedQuiet e n l t).phase (u:=9) u)
  have g := deliver z.1 z.2 10
  rw [resume]
  refine ⟨g.2,?_⟩
  intro i r
  by_cases m : i<t
  · rw [change,if_pos m]
    exact ((Line.genuine p (pad e) (n+1)).2.1.2.2 l i).2.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
  rw [resume]
  exact g.1.2 j (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
