import Rule30.CompassSchedule

/-!
The same list of commands runs forever from a periodic exterior.
A finite prefix can supply its initial count. For finite schedules
followed by plain travel, every schedule uses the 101-site stock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Schedule
open Ruler
open Motion (Tape)
open FiniteDriver (Machine)

def wire (u : List Op) := (encode u).source

theorem wire_eq (u : List Op) : load u (wire u)=wire u := by
  cases u with
  | nil => rfl
  | cons o u =>
    rw [← encode_ok,wire]
    exact Machine.fixed _ (o.delayed.comp _)

def iterate (u : List Op) (c : Nat) : Nat → Nat
  | 0 => c
  | n+1 => result u (iterate u c n)

def valid (u : List Op) (c : Nat) := ∀ n, allowed u (iterate u c n)

variable {u v : List Op} {x : Row} {c : Nat} {w : Tape}

theorem loop (h : Ready c (wire u) x) (e : valid u c) (n : Nat) :
    Ready (iterate u c n) (wire u) (atTime x (ticks u*n) (width u*n)) := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.mul_zero,zero,iterate];exact h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,iterate,join]
    apply execute u _ (e n)
    rw [wire_eq]
    exact ih

def runRow (v u : List Op) (c : Nat) := place (load v (wire u)) c

theorem cycle (h : allowed v c) (e : valid u (result v c)) (n : Nat) :
    Ready (iterate u (result v c) n) (wire u)
      (atTime (runRow v u c) (ticks v+ticks u*n) (width v+width u*n)) := by
  rw [join]
  exact loop (execute v (ready _ c) h) e n

theorem visit (a b : List Op) (h : allowed v c) (e : valid (a++b) (result v c))
    (n : Nat) (ok : allowed a (iterate (a++b) (result v c) n)) :
    Ready (result a (iterate (a++b) (result v c) n)) (load b (wire (a++b)))
      (atTime (runRow v (a++b) c) (ticks v+ticks (a++b)*n+ticks a)
        (width v+width (a++b)*n+width a)) := by
  rw [join]
  apply boundary a b _ ok
  rw [wire_eq]
  exact cycle h e n

theorem periodic (h : allowed v c) (u : List Op) :
    ∃ (a : Int) (p : Nat), 0<p ∧ ∀ d, (∀ j<a, runRow v u d (j-p)=runRow v u d j) ∧
      ∀ j, gap d+31≤j → runRow v u d j=false := by
  obtain ⟨k,b,hb,_,rep⟩ := (encode u).periodic
  let y := runRow v u c
  let t := ticks v
  let r := width v
  have m : Ready (result v c) (wire u) (atTime y t r) := execute _ (ready _ _) h
  have left (j : Int) (lo : j< -↑r) : frame y t j=wire u (-1-j-r).toNat := by
    have e := m.2 (-1-j-r).toNat
    rwa [atTime,shift,show (-1:Int)-↑(-1-j-r).toNat+ -↑r=j by omega] at e
  have e : Pulse.eventuallyRepeats y := by
    apply Pulse.half_period t t b (-↑r-k-b) hb
    intro j lo
    rw [left _ (by omega),left _ (by omega),
      show (-1-j-r).toNat=(-1-(j+b)-r).toNat+b by omega]
    exact rep _ (by omega)
  obtain ⟨a,p,hp,eq⟩ := e
  refine ⟨min a 0,p,hp,fun d => ⟨?_,fun j hi => blank _ _ _ hi⟩⟩
  intro j lo
  unfold runRow
  rw [common _ d c _ (by omega)]
  exact (eq j (by omega)).trans (common _ c d _ (by omega))

def bare (d : Nat) := stock 0 (-1-d)

def offset (u : List Op) : Int := (↑(width u)-11*ticks u)%101

def finite (u : List Op) (c : Nat) := shift (place (load u bare) c) (-offset u)

theorem finite_left (h : allowed u c) (d : Nat) (j : Int)
    (lo : j< -↑(width u)-24*ticks u) : finite u d j=stock 0 j := by
  have b : 0≤offset u := by unfold offset;omega
  have e : finite u d j=finite u c j := common _ d c _ (by omega)
  rw [e]
  apply recover_left _ (ticks u) (-↑(width u)) _ _ lo
  intro k hk
  have a := (execute u (ready (load u bare) c) h).2 (-1-k+offset u-width u).toNat
  rw [atTime,shift,show (-1:Int)-↑(-1-k+offset u-width u).toNat+ -↑(width u)=
      k+ -offset u by omega,bare] at a
  rw [finite,move,shift,a,stock,stock]
  apply bit.same
  unfold offset at *
  omega

theorem finite_right (u : List Op) (c : Nat) (j : Int) (hi : gap c+131≤j) :
    finite u c j=false := by
  have e : offset u<101 := by unfold offset;omega
  exact blank _ _ _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Port.Schedule
