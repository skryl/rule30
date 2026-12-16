import Rule30.WatchHeadCanalPoll

/-!
The nonempty masks need only a finite eastern margin. Beyond it
a different arbitrary row may be supplied on every tick. With no
edits anywhere the intact periodic medium remains quiet on its own.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
open Repetition (vote Receipt Follows)

variable {d : Int} {a b c : Bool} {x : Row} {y : Nat → Row}
def Input (x : Row) (d : Int) (a b c : Bool) :=
  ∀ i ≤ d+288, x i=row d a b c i

theorem ready (d : Int) (a b c : Bool) : Input (row d a b c) d a b c :=
  fun _ _ => rfl

theorem Input.shore (h : Input x d a b c) : Lower x d 11 := by
  intro i
  rw [h _ (by omega),Poll.shore]

theorem Input.send (u : Input (y 0) d a b c) (f : Follows y (d+60))
    (v : vote a b c=true) (n : Nat) :
    Receipt y (d-41*↑(n+1:Nat)) (285+129*n) := by
  induction n with
  | zero =>
    obtain ⟨h,e⟩ := launch d v
    rw [show d-41*↑(0+1:Nat)=d-41 by omega,Nat.mul_zero,Nat.add_zero]
    have l : ∀ i ≤ d+60+228, y 0 i=lay (d-41) 12 (west a b c) i :=
      fun i k => (u i (by omega)).trans (station d a b c i (by omega))
    have r := f.sent (s:=0) l e (by omega)
    rw [Nat.zero_add] at r
    refine ⟨r,?_⟩
    intro m i g
    have q := f.clear (s:=0) l (h.dark m i g) (by omega)
    rwa [Nat.zero_add] at q
  | succ n ih =>
    rw [show d-41*↑(n+1+1:Nat)=d-41*↑(n+1:Nat)-41 by omega,
      show 285+129*(n+1)=285+129*n+129 by omega]
    exact ih.next f (by omega)

theorem Input.hold (u : Input (y 0) d a b c) (f : Follows y (d+60))
    (v : vote a b c=false) (m : (a || b || c)=true) (n : Nat) :
    Locked (y (277+n)) d (11+277+n) := by
  induction n with
  | zero =>
    have l : ∀ i ≤ d+60+228, y 0 i=lay d 11 (word a b c) i :=
      fun i k => (u i (by omega)).trans (stand d a b c i (by omega))
    have q := f.held (s:=0) l (lock d v m).2 (by omega)
    rwa [Nat.zero_add] at q
  | succ n ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc]
    have r : Locked (run (y (277+n)) 1) d (11+277+n+1) := ih.step.2
    exact f.held (s:=277+n) (fun _ _ => rfl) r (by omega)

theorem Input.block (u : Input (y 0) d a b c) (f : Follows y (d+60))
    (v : vote a b c=false) (m : (a || b || c)=true) (n t : Nat) :
    ¬hit (y t) (d-41*↑n) := by
  by_cases h : t<277
  · have l : ∀ i ≤ d+60+228, y 0 i=lay d 11 (word a b c) i :=
      fun i k => (u i (by omega)).trans (stand d a b c i (by omega))
    have e := f.clear (s:=0) l ((lock d v m).1.dark n t h) (by omega)
    rwa [Nat.zero_add] at e
  have e := (u.hold f v m (t-277)).forever n 0
  rwa [Nat.add_sub_of_le (by omega : 277 ≤ t),run] at e

theorem intact (d : Int) (t n : Nat) : Lower (sea d t) (d+533*↑n) t := by
  intro i
  rw [sea,show ((d-(d+533*↑n-↑i))%533).toNat=i%533 by omega,period]

theorem undisturbed (d : Int) (t u n : Nat) :
    Lower (run (sea d t) u) (d+533*↑n) (t+u) := by
  induction u generalizing n with
  | zero => exact intact _ _ _
  | succ u ih =>
    apply (ih n).next
    have e := (ih (n+1)).far 12
    rwa [show d+533*↑(n+1:Nat)-41*↑(12+1:Nat)=d+533*↑n by omega] at e

theorem cycle (d : Int) (t u : Nat) : run (sea d t) u=sea d (t+u) := by
  funext i
  let n := (i-d).toNat
  let k := (d+533*↑n-i).toNat
  have h : i=d+533*↑n-↑k := by unfold k n;omega
  rw [h]
  exact (undisturbed d t u n k).trans (intact d (t+u) n k).symm

theorem calm (d : Int) (t : Nat) : Off (sea d t) d := by
  intro n k
  rw [cycle]
  have h := (intact d (t+k) 1).far (12+n)
  rwa [show d+533*↑(1:Nat)-41*↑(12+n+1:Nat)=d-41*↑n by omega] at h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
