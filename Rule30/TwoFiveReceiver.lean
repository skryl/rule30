import Rule30.TwoFiveHandoff

/-!
A single raw site becomes either of two canonical five-state packets.
No cells on its right need to be known. It can arrive on any tick.
An edit of that one site alone inverts the choice at the same date.
-/
namespace Rule30.Two.Feedback.Five.Receiver
open Control Recurrent Packet Routing Routing.Op

def result (b : Bool) : State := if b then 4 else 0

def codes : List Nat := [207442,278445,140453,140453,140453]

private def plans (b : Bool) : Dense.Steps :=
  if b then [(3,"31333"),(6,"31333"),(7,"13333"),(8,"13333"),(8,"13333")]
  else [(4,"13333"),(6,"33313"),(8,"33133"),(8,"13333"),(10,"31333")]

theorem safe : codes.all Dense.safe=true := by decide +kernel

private theorem checked (b : Bool) :
    check (result b) codes (plans b) 1 b.toNat=true := by decide +revert +kernel

theorem jump {x y : Row} (h : LeftEq x (Dense.load codes y)) :
    Held (frame x 5) y (result (x 0)) := by
  have a : Has x 0 1 (x 0).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.zero_add]
    cases x 0 <;> rfl
  exact run_all (qs:=codes) (ps:=plans (x 0)) (y:=y) (s:=result (x 0)) safe h a (checked (x 0))

private def shift : Op := ⟨1,2,0,1⟩

private theorem secure : shift.Safe := by constructor <;> decide +kernel

def pad : Nat → Row → Row
  | 0,y => y
  | k+1,y => shift.load (pad k y)

def advance (x : Row) (k : Nat) : Row := fun i => run x k (i-k)

theorem link {x y : Row} {k : Nat} (h : LeftEq x (pad k y)) :
    LeftEq (advance x k) y ∧ advance x k 0=x 0 := by
  induction k generalizing x with
  | zero =>
    have a : advance x 0=x := by funext i;simp [advance,run]
    rw [a];exact ⟨h,rfl⟩
  | succ k ih =>
    rw [pad] at h
    obtain ⟨a,b⟩ := readied secure h
    have p : Has x (-2) 2 0 := a
    have f : x (-2)=false := (p 0 (by decide)).symm
    have g : x (-1)=false := (p 1 (by decide)).symm
    have j : shift.turn x 0=x 0 := by
      change localRule (x (-2)) (x (-1)) (x 0)=_
      rw [f,g];cases x 0 <;> rfl
    have e : advance x (k+1)=advance (shift.turn x) k := by
      have t : shift.turn x=fun i => run x 1 (i-1) := by
        funext i
        change run x 1 (i+1-2)=_
        rw [show i+1-2=i-1 by omega]
      funext i
      rw [advance,advance,t,translate,Nat.add_comm k,run_add]
      congr 1
      omega
    rw [e]
    exact ⟨(ih b).1,(ih b).2.trans j⟩

def chunks (t : Nat) := (t+12)/13
def slack (t : Nat) := 13*chunks t-t
def rounds (t : Nat) := chunks t+5
def site (t : Nat) : Int := -6*↑(chunks t)+↑(slack t)
def focus (t : Nat) (x : Row) : Row := fun i => x (i+site t)
def arm (t : Nat) (d : Device) :=
  pad (slack t) (Dense.load codes (d.strip (Handoff.delay (rounds t) d)))
def board (t : Nat) (d : Device) := Handoff.board (rounds t) d
def date (t : Nat) (d : Device) := Handoff.date (rounds t) d

def Ready (v : Row) (t : Nat) (d : Device) := LeftEq (focus t v) (arm t d)

theorem timing (t : Nat) : t+slack t=13*chunks t ∧ slack t≤12 ∧ -(t:Int)≤site t := by
  unfold site slack chunks
  omega

theorem transfer {t : Nat} {d : Device} {v : Row} (h : Ready v t d) :
    d.Live (Handoff.arrival (rounds t) t v) (Handoff.endTape (rounds t) d)
      (result (v (site t))) := by
  unfold Ready arm at h
  obtain ⟨p,a⟩ := link h
  have q := jump p
  rw [a,focus,Int.zero_add] at q
  have e : Handoff.arrival (rounds t) t v=frame (advance (focus t v) (slack t)) 5 := by
    funext i
    have b := (timing t).1
    have j : focus t v=fun k => v (k-(-site t)) := by funext k;unfold focus;congr;omega
    unfold Handoff.arrival frame advance
    rw [j,translate,← run_add,translate,
      show 13*rounds t-t=slack t+13*5 by unfold rounds;omega]
    congr 1
    unfold site rounds
    omega
  rw [e]
  exact q

theorem live {t : Nat} {d : Device} {x : Row} (h : Ready (run x t) t d) :
    d.Live (frame x (rounds t)) (Handoff.endTape (rounds t) d)
      (result (run x t (site t))) := by
  have q := transfer h
  have e : Handoff.arrival (rounds t) t (run x t)=frame x (rounds t) := by
    funext i
    have b := (timing t).1
    rw [Handoff.arrival,← run_add,show t+(13*rounds t-t)=13*rounds t by unfold rounds;omega]
    rfl
  rwa [e] at q

theorem pulse {t : Nat} {d : Device} {x : Row} (h : Ready (run x t) t d) (u : Nat) :
    detector.fires (run (board t d x) u) ↔
      u=date t d ∧ d.action (result (run x t (site t)))=0 := Handoff.pulse (live h) u

theorem edited {t : Nat} {d : Device} {x : Row} (h : Ready (run x t) t d) (u : Nat) :
    detector.fires (run (board t d (toggle (run x t) (site t))) u) ↔
      t+u=date t d ∧ d.action (result (!(run x t (site t))))=0 := by
  have a := timing t
  have e : Ready (toggle (run x t) (site t)) t d := by
    intro i hi
    unfold focus
    rw [toggle,if_neg (by omega)]
    exact h i hi
  have g := Handoff.resumed (Handoff.guarded (live h))
    (by unfold rounds;omega : t≤13*rounds t)
    (by intro i hi;exact if_neg (by omega : i≠site t)) (transfer e) u
  rw [toggle,if_pos rfl] at g
  exact g

end Rule30.Two.Feedback.Five.Receiver
