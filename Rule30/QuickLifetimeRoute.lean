import Rule30.QuickLifetimeQuiet
import Rule30.QuickLifetimeTail

/-!
The long pulse channel and its literal input cells are unchanged.
A different left patch steers the arriving data into the register.
-/
namespace Rule30.Quick.Seven.Life
open Jump (source time)
open Repeater (frame landed)
open Lifetime (ground Stored lamp)
open Decade (rewind packed)

def socket (s : Bool) := rewind (ground 11) (control s) 0 24
def left (n : Nat) (s : Bool) := rewind (socket s) Jump.schedule 0 (time n)
def initial (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  packed (left n (Jump.positive g)) (frame n g a b u)
def entry (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  select (Jump.positive g) (landed n g a b u)
def date (n : Nat) := time n+24

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem after (j : Nat) : initial n g a b u (↑(time n)+38+↑j)=u.testBit j := by
  have e := Repeater.after n g a b u j
  rw [initial,show (↑(time n):Int)+38+↑j=1+↑(time n+37+j) by omega,Decade.east]
  rw [Repeater.initial,show (↑(time n):Int)+38+↑j=1+↑(time n+37+j) by omega,Decade.east] at e
  exact e

theorem raw (i : Int) :
    initial n g a b u i=if i=Jump.first n then a else if i=Jump.second n then b
      else initial n g false false u i := by
  by_cases h : i≤0
  · unfold initial packed
    rw [if_pos h,if_pos h,if_neg (by unfold Jump.first;omega),if_neg (by unfold Jump.second;omega)]
  have e := Repeater.raw n g a b u i
  unfold initial
  unfold Repeater.initial at e
  simp only [packed,if_neg h] at e ⊢
  exact e

private theorem arrived (j : Nat) (l : j≤time n) :
    Jump.Fits (run (source n (Jump.select g) a b) j)
      (Decade.word (frame n g a b u) Jump.schedule j) (time n+37-j) := by
  induction j with
  | zero => exact Repeater.agree _ _ _ _ _
  | succ j ih =>
    have v := ih (by omega)
    rw [show time n+37-j=time n+37-(j+1)+1 by omega] at v
    have r := v.step
    rw [(Jump.prepared _ _ _ _).track j (by omega) 0 (by decide)] at r
    exact r

theorem receiver :
    Decade.Accepts (landed n g a b u) (control (Jump.positive g)) 24 ∧
    (∀ t, t<24 → Muted (Decade.word (landed n g a b u) (control (Jump.positive g)) t)) ∧
    Lifetime.Ready (Program.value g a b) (entry n g a b u) ∧
    (entry n g a b u).testBit 8=Program.value g a b := by
  obtain ⟨i,h⟩ := Repeater.signal n (Jump.select g) a b
  have y : Agree (landed n g a b u) (Repeater.payload (Jump.pulse (Jump.select g) a b) i) 37 :=
    fun j l => ((arrived n g a b u _ (by omega)) j (by omega)).symm.trans (h j l)
  have v := steer y (Jump.positive g)
  rw [Jump.valid] at v
  exact v

theorem land : run (initial n g a b u) (time n)=packed (socket (Jump.positive g)) (landed n g a b u) :=
  (Repeater.accepted n g a b u).final _

theorem operating : run (initial n g a b u) (date n)=Lifetime.row (entry n g a b u) := by
  rw [date,run_add,land]
  exact (receiver n g a b u).1.final _

theorem ready :
    Stored (Program.value g a b) (run (initial n g a b u) (date n)) ∧
    run (initial n g a b u) (date n) 9=Program.value g a b := by
  rw [operating]
  have y := (receiver n g a b u).2.2
  exact ⟨⟨_,y.1,rfl⟩,y.2⟩

def early := Lifetime.token 0 8 45 (by decide)
def late := Lifetime.token 0 8 234 (by decide)
def Cue (u : Row) := early.fires u ∨ late.fires u

theorem cue (r : Decade.Rail) (x : Nat) : Cue (packed r x) ↔ x%256=45 ∨ x%256=234 := by
  unfold Cue
  exact or_congr (by simpa using Lifetime.fires 0 8 45 (by decide) (by decide) r x)
    (by simpa using Lifetime.fires 0 8 234 (by decide) (by decide) r x)

private theorem silent (r : Decade.Rail) {x : Nat} (h : Muted x) :
    ¬lamp.fires (packed r x) ∧ ¬Cue (packed r x) := by
  rw [Lifetime.lamp_fires,cue]
  unfold Muted at h
  omega

theorem quiet (t : Nat) (l : t<date n) :
    ¬lamp.fires (run (initial n g a b u) t) ∧ ¬Cue (run (initial n g a b u) t) := by
  by_cases h : t<time n
  · have a1 := (Repeater.accepted n g a b u).run (socket (Jump.positive g)) t (by omega)
    change run (initial n g a b u) t=_ at a1
    rw [a1]
    apply silent
    exact before n (Jump.select g) a b (fun i q => Repeater.agree n g a b u i (by omega)) t h
  have e := (receiver n g a b u).1.run (ground 11) (t-time n) (by unfold date at l;omega)
  change run (packed (socket (Jump.positive g)) (landed n g a b u)) (t-time n)=_ at e
  rw [show t=time n+(t-time n) by omega,run_add,land,e]
  apply silent
  exact (receiver n g a b u).2.1 _ (by unfold date at l;omega)

end Rule30.Quick.Seven.Life
