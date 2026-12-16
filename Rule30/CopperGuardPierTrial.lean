import Rule30.CopperGuardPierResult

/-!
The ordinary queue interpretation and the diagnostic edit in
laboratory coordinates. Only the unedited row defines the run.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

open Track.Fixed (source)

theorem noHigh {p : Program} {w : Word} {j : Nat} (i : Int) (h : Ready p w j)
    (k : Nat) (z : Word) :
    ¬parse (current p w) (raw p).length (altered p w i j) k (true::z)=true := by
  have u := h.2.1
  cases e : (state p w j).tape with
  | nil => rw [e] at u;exact nomatch u
  | cons b v =>
    rw [e,List.head?_cons,Option.some.injEq] at u
    subst b
    exact rejected p w i j (fun m l => h.1 m (by omega)) true v e k z

variable (x y : Nat)

def seen (k : Nat) : Row := fun r =>
  run (row x y) (atTime x y k) (place source (tape x y) (position x y) (atTime x y k) r)

def recheck : Row := fun r =>
  test x y (place source (tape x y) (position x y) (issue x y) r)

theorem trace {k : Nat} (a : active x y k) (l : Nat) (v : Word) :
    parse (reader x y) (raw source).length (seen x y k) l v=true ↔
      k=l ∧ v=(queue x y k).tape := by
  unfold seen
  rw [installed]
  exact parses source (tape x y) (position x y) a _ _

theorem successive {k : Nat} (a : active x y (k+1)) :
    ∃d,0<d ∧ (∀n,Move (reader x y) (Queue.Fast.shape source) (seen x y k) n ↔ n=d) ∧
      atTime x y (k+1)=atTime x y k+scale source*d := by
  unfold seen
  rw [installed]
  exact advance source (tape x y) (position x y) (j:=k) a

theorem loss (k : Nat) (v : Word) :
    ¬parse (reader x y) (raw source).length (recheck x y) k (true::v)=true := by
  unfold recheck
  rw [test,installed]
  exact noHigh (position x y) (fixed x y) k v

theorem trial (h : y<x) :
    ∃d, span source≤d ∧ port x y+↑d=0 ∧
      FirstAlarm source (row x y) (issue x y+d) ∧
      (∀s<d,run (test x y) s 0=run (run (row x y) (issue x y)) s 0) ∧
      run (test x y) d 0≠run (run (row x y) (issue x y)) d 0 ∧
      (∀s≤d,¬Alarm source (test x y) s) := by
  obtain ⟨d,g⟩ := flight x y h
  rw [test,installed]
  exact ⟨d,g.long,g.cross,g.first,g.before,g.reversed,g.veto⟩

theorem arbitrarily_late (n : Nat) :
    ∃x y, n<command x y ∧ (tape x y).length<command x y ∧
      ∃d, FirstAlarm source (row x y) (issue x y+d) ∧ ¬Alarm source (test x y) d := by
  have l := GuardPrompt.many (n+1) n
  have a := (generated (n+1) n).1
  obtain ⟨d,_,_,e,_,_,v⟩ := trial (n+1) n (Nat.lt_succ_self _)
  exact ⟨_,_,by omega,a,d,e,v d (Nat.le_refl _)⟩

end Rule30.Copper.GuardPier
