import Rule30.CompassBellApertureSevenSoundPortTideSend

/-!
A single moving ray belongs to the newly appended flag, at the
same bit of that flag on every later launch until consumption.
Editing the ray on a diagnostic copy at the first storage date
vetoes every high parse at that depth, irrespective of the prefix.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare.Focus
open Pulse (Word)
open Ruler (frame)

variable {p : Plan.Target} {w u v : Word} {c : Clock} {j i r : Nat}

theorem fifo (d : Nat) (l : d≤u.length) (a : tape p w j=u++true::v) :
    ∃y z,tape p w (j+d)=y++true::z ∧ y.length+d=u.length := by
  induction d generalizing u j v with
  | zero => exact ⟨u,v,a,rfl⟩
  | succ d ih =>
    cases u with
    | nil => contradiction
    | cons b u =>
      let s := Path.state (source p w).prog (key p) j
      let z := if b then (source p w).prog.rules s.phase else []
      have d' : tape p w (j+1)=u++true::(v++z) := by
        change (Path.state (source p w).prog (key p) (j+1)).tape=_
        change s.tape=(b::u)++true::v at a
        rw [Path.successor]
        change (CTS.next s).tape=_
        rw [CTS.next,a,List.cons_append]
        cases b <;> simp [z]
      obtain ⟨y,v',t,q⟩ := ih (by rw [List.length_cons] at l;omega) d'
      exact ⟨y,v',by rwa [show j+(d+1)=j+1+d by omega],by rw [List.length_cons];omega⟩

def modified (c : Clock) (i r n : Nat) : Row :=
  fun z=>run (Chorus.edited c (5*i) r) (c.P*n-r) (z+↑(c.P*n:Nat))

theorem agrees (c : Clock) (i : Nat) :
    Chorus.pivot c (5*i)=pivot c i := by
  unfold Chorus.pivot pivot
  rw [show Chorus.address (5*i)=address i by
    unfold Chorus.address address Chorus.command command;omega]

theorem alteredAt (c : Clock) (i r t : Nat) (l : r≤c.P*t) :
    Rightmost (modified c i r t) (c.row t) (pivot c i) := by
  rw [←agrees]
  exact Chorus.altered l

theorem wire (g : Installed p w c) (a : tape p w j=u++true::v)
    (q : j+u.length=command i) (d : Nat) (l : d≤u.length) :
    let n := age p w (j+d)
    ∃y z,y.length+d=u.length ∧
      c.parse (c.row n) (3*(j+d)) (y++true::z)=true ∧
      pivot c i=c.tap (Queue.limit (3*(j+d)) y+1) ∧
      ∀k a b,a.length=y.length →
        c.parse (modified c i (c.P*age p w j) n) k (a++true::b)=false := by
  obtain ⟨y,z,h,t⟩ := fifo d l a
  have e : tape p w (j+d)≠[] := by rw [h];simp
  have f := g.ageAt e
  rw [h] at f
  have x : pivot c i=c.tap (Queue.limit (3*(j+d)) y+1) := by
    unfold pivot address Queue.limit
    congr 1
    omega
  refine ⟨y,z,t,(c.parsed f ..).mpr ⟨rfl,rfl⟩,x,?_⟩
  have t' : age p w j≤age p w (j+d) := by
    by_cases v' : d=0
    · rw [v'];exact Nat.le_refl _
    exact Nat.le_of_lt (g.earlier (by omega) e)
  have m := alteredAt c i _ _ (Nat.mul_le_mul_left c.P t')
  rw [x] at m
  exact erased f m

theorem cutOff (l : r≤c.P*age p w (command i))
    (a : High (run c.x (c.P*age p w (command i))) (spot c i (age p w (command i)))) :
    ¬Pulse (run (Chorus.edited c (5*i) r) (c.P*age p w (command i)-r))
      (spot c i (age p w (command i))) := by
  exact veto a (alteredAt c i _ _ l).1

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
