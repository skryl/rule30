import Rule30.CompassCaliperDrift

/-!
A command uses only record outcomes, the finite table and
the lower head. In the Siren compiler a positive symbol is
never a singleton. Consequently every actual nonempty write
passes the nonempty-survivor precondition of the scale proof.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open ForwardTandem (opening)
open ForwardSlice (Device device)
open Queue (data production)
open CTS (Config next)
open Plan (Target)
open Siren (target)
open Pulse (Word)

structure State where
  view : View
  slot : Nat

def Step (d : Nat) (q : Device) (x : State) (b : Bool) (y : State) :=
  ∃ v, Read d x.view (some b) v ∧ Append v (q.amount (3*x.slot) b) y.view ∧
    y.slot=(x.slot+1)%q.size

def Tracks (p : Target) (x : State) (c : Config (target p).prog) :=
  x.slot=c.phase.val ∧ Swing.Ended c.tape ∧
    ∃ n, c.phase=Queue.phase (target p).prog (3*n) ∧
      x.view=deck (target p).prog (opening n c.tape)

abbrev dim (p : Target) := (data (target p).prog).length

variable {d : Nat} {q : Device} {x y z : State} {b f : Bool}
variable {p : Target} {c : Config (target p).prog} {v : View}

theorem Step.unique (a : Step d q x b y) (h : Step d q x f z) : b=f ∧ y=z := by
  obtain ⟨_,j,l,u⟩ := a
  obtain ⟨_,k,m,g⟩ := h
  obtain ⟨e,rfl⟩ := j.unique k
  obtain rfl := Option.some.inj e
  cases y;cases z
  exact ⟨rfl,(State.mk.injEq ..).mpr ⟨l.unique m,u.trans g.symm⟩⟩

theorem rest {w : Word} (h : Swing.Ended (true::w)) : w≠[] := by
  rintro rfl
  rcases h with z|⟨u,e⟩
  · contradiction
  have a := congrArg List.length e
  simp at a
  rw [a] at e
  contradiction

theorem Tracks.read (h : Tracks p x c) : ∃ a, Read (dim p) x.view c.tape.head? a := by
  obtain ⟨_,_,n,_,e⟩ := h
  rw [e]
  cases c.tape with
  | nil => exact ⟨_,vacant (target p).prog n⟩
  | cons _ _ => exact ⟨_,pop (target p).prog n _ _⟩

theorem Tracks.command (h : Tracks p x c) (a : c.tape.head?=some b) :
    ∃ y, Step (dim p) (device (target p).prog) x b y ∧ Tracks p y (next c) := by
  let q := (target p).prog
  obtain ⟨i,u,n,e,g⟩ := h
  have safe : Swing.Ended (next c).tape := Swing.Ended.advance (p:=p) u
  cases c with
  | mk j w =>
    dsimp only at i u e g a
    subst j
    cases w with
    | nil => contradiction
    | cons v w =>
      obtain rfl := Option.some.inj a
      let out := production q (3*n) v
      have turn : next (Config.mk (Queue.phase q (3*n)) (v::w))=
          Config.mk (Queue.phase q (3*(n+1))) (w++out) := by
        rw [Nat.mul_succ]
        cases v <;> simp [out,next,production] <;> exact Fin.ext (Queue.rotation ..)
      let row := deck q (opening (n+1) (w++out))
      refine ⟨⟨row,(x.slot+1)%q.size⟩,?_,?_,safe,?_⟩
      · refine ⟨_,g.symm ▸ pop q n v w,?_,rfl⟩
        rw [i,(ForwardDelay.entries ..).1]
        cases v with
        | false =>
          change Append (deck q (opening (n+1) w)) 0 (deck q (opening (n+1) (w++[])))
          simp [Append]
        | true => exact append q (n+1) (rest u) _
      · rw [turn]
        dsimp only
        rw [i,Nat.mul_succ]
        exact Queue.rotation q (3*n)
      rw [turn]
      exact ⟨n+1,rfl,rfl⟩

theorem Tracks.advance (h : Tracks p x c)
    (g : Step (dim p) (device (target p).prog) x b y) :
    Tracks p y (next c) ∧ c.tape.head?=some b := by
  obtain ⟨_,r,_,_⟩ := id g
  obtain ⟨_,s⟩ := h.read
  have e := (s.unique r).1
  obtain ⟨_,k,z⟩ := h.command e
  obtain rfl := (g.unique k).2
  exact ⟨z,e⟩

end Rule30.Rotor.Front.Pair.Compass.Caliper
