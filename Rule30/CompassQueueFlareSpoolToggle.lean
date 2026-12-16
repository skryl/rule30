import Rule30.CompassQueueFlareSpoolCode

/-! A single change at the later contact of any station redirects the rest of the orbit. On the quiet row it produces the same passing profile seen by the ordinary inputs on every subsequent station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

open Drift.Scan.Switch (pulse caught joins stopped silent fired)

def lineAt (k s : Nat) := line (k-s)
def route (k : Nat) (b : Bool) : Row := if b then yes k else bare
def test (k : Nat) (b : Bool) (s : Nat) := watch (route k b) s (k-s)

variable {k r s d q : Nat} {x : Row} {b : Bool}

theorem previous (l : 0<s) (u : s≤k) :
    brief (test k b s) s=false := by
  rw [brief,test,watch,if_pos (by unfold start testAt;omega),route]
  cases b
  · rw [if_neg (by decide),Mill.Socket.orbit,same (j:=47) (by unfold start;omega)];decide
  have v := (approach l u).read.2
  rw [←run_add,show entry s+4=start s by unfold start entry;omega] at v
  exact v

theorem changed (k s : Nat) (b : Bool) :
    test k b s (testAt s)=Copy.flip (run (route k b) (testAt s)) (lineAt k s) := by
  rw [test,Drift.Scan.Switch.single,if_neg (by omega),Nat.sub_self,run];rfl

theorem current (l : 0<s) (u : s≤k) (b : Bool) :
    late (test k b s) s (k-s)=(!b) ∧ late (test k b s) s 0=(!b && decide (k=s)) := by
  rw [late,late,previous l u,changed,Copy.flip,lineAt,if_pos rfl]
  have g : line 0=line (k-s) ↔ k=s := by unfold line;omega
  have v := (positive l u).2
  have z := (approach l u).read.2
  rw [←run_add,show entry s+4=start s by unfold start entry;omega] at z
  simp only [late,brief,z,Bool.not_false,Bool.and_true] at v
  have c := Drift.Scan.Switch.comparison u
  have o : run bare (testAt s) (line 0)=true := by
    rw [Mill.Socket.orbit,same (j:=126) (by unfold line testAt;omega)];decide
  cases b
  · simp [route,Copy.flip,g,c.2,o]
  by_cases p : k=s
  · subst k
    simp [route,Copy.flip];simpa using c.1
  have y : run (yes k) (testAt s) (line 0)=true := by
    simpa [show k-s≠0 by omega] using v.2
  simp [route,Copy.flip,g,p,c.1,y]

theorem activated (h : 0<d) (l : d≤q) (s : Nat) :
    travels (watch bare s q) (s+d) (q-d) := by
  have v := (joins q).flight (22*d-3)
  rw [←run_add,show 50+26*(22*d-3)=572*d-28 by omega,
    show -17+286*(q:Int)-13*↑(22*d-3:Nat)=9+(13+286*↑(q-d:Nat)) by omega,
    decide_eq_true (by omega : (22*d-3)%2=1),Bool.false_xor] at v
  rw [travels,watch,if_neg (by unfold entry testAt;omega),Drift.Scan.Switch.periodic,
    show entry (s+d)-testAt s=572*d-28 by unfold entry testAt;omega,
    Cut.PulseAt,slideWord]
  refine ⟨?_,v.2⟩
  intro i p
  rw [slide,v.1 _ (by omega)];congr 1;omega

theorem remaining (h : 0<d) (l : d≤q) (s : Nat) :
    Reads (watch bare s q) (s+d) (q-d) true := by
  apply carrier (activated h l s) (caught h l s)
  · rw [watch,if_neg (by unfold entry testAt;omega),watch,
      if_neg (by unfold start testAt;omega),←run_add,
      show entry (s+d)-testAt s+4=start (s+d)-testAt s by unfold entry start testAt;omega]
  rw [watch,if_neg (by unfold arrive testAt;omega),watch,
    if_neg (by unfold testAt;omega),←run_add,
    show arrive (s+d)-testAt s+2=testAt (s+d)-testAt s by unfold arrive testAt;omega]

theorem towards (a : s<r) (u : r≤k) : Reads (test k false s) r (k-r) true := by
  have h := remaining (by omega : 0<r-s) (by omega : r-s≤k-s) s
  rw [show s+(r-s)=r by omega,show k-s-(r-s)=k-r by omega] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle
