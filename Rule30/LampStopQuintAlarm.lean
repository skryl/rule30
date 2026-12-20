import Rule30.LampStopQuintReceiver

/-!
The ordinary five-state register can feed an all-time detector. True
polarity admits state 3 alone. False polarity admits every other state.
A final p command sends exactly state 0 to state 3. The first hit is a
single ordinary 193-site event at a fixed absolute location.
-/
namespace Rule30.LampStop.Quint.Alarm
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 1400000

def time (n : Nat) := 30*n+7
def port (d n : Nat) := Dock.port d+8+12*↑n

def stock (d : Nat) (c : Bool) : List Act → Row
  | [] => Receiver.endcap d c
  | a :: v => bundle (port d (v.length+1)) a 0 (stock d c v)

def board (d : Nat) (c : Bool) (v : List Act) (s : State) :=
  face (port d v.length) s (stock d c v)

def row (v : List Act) (s : State) (c : Bool) := board (time v.length) c v s

variable {x : Row} {d k : Nat} {c b : Bool} {a : Act} {u v : List Act} {s : State}

theorem one (h : Fits x (port d (a :: v).length) (board d c (a :: v) s)) :
    Fits (run x 30) (port d v.length) (board d c v (a.apply s)) := by
  let j := port d (v.length+1)
  have z : Fits x j (bundle j a s (stock d c v)) := by
    intro i l
    rw [h _ l,board,face,stock,List.length_cons]
    split
    · rename_i e
      exact same _ _ _ _ _ e
    · rename_i e
      rw [bundle,plant,if_neg e,if_pos l]
  rw [bundle] at z
  have f := step (step z (valid _)) (first_valid _ _)
  rw [show j-4-4=j-8 by omega] at f
  have r := step f (second_valid _ _)
  have w : j-12=port d v.length := by unfold j port;omega
  rw [←run_add,←run_add,show j-8-4=j-12 by omega,w] at r
  exact r

theorem run_prefix (h : Fits x (port d (u ++ v).length) (board d c (u ++ v) s)) :
    Fits (run x (30*u.length)) (port d v.length) (board d c v (eval u s)) := by
  induction u generalizing x s with
  | nil => simpa [eval,run] using h
  | cons a u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval]
    exact ih (one h)

theorem signal (h : Fits x (port d v.length) (board d c v s))
    (l : k+time v.length=d) (t : Nat) :
    detector.fires (run x t) ↔ t+k=Dock.date d ∧ decide (eval v s=3)=c := by
  have h' : Fits x (port d (v ++ []).length) (board d c (v ++ []) s) := by
    rw [List.append_nil];exact h
  have r := run_prefix h'
  rw [board,stock,show port d [].length=Dock.port d+8 by simp [port]] at r
  have b := Receiver.release r
  have e : d-k=30*v.length+7 := by unfold time at l;omega
  rw [←run_add,←e] at b
  rw [Sentry.reached (k:=k) (d:=d) (by omega) b.1,b.2]
  cases c <;> cases decide (eval v s=3) <;> simp

theorem fires (v : List Act) (s : State) (c : Bool) (t : Nat) :
    detector.fires (run (row v s c) t) ↔
      t=Dock.date (time v.length) ∧ decide (eval v s=3)=c :=
  signal (x:=row v s c) (s:=s) (c:=c) (v:=v) (d:=time v.length) (k:=0)
    (fun _ _ => rfl) (by omega) t

theorem accepts (v : List Act) (s : State) (t : Nat) :
    detector.fires (run (row (v ++ [.p]) s true) t) ↔
      t=Dock.date (time (v.length+1)) ∧ eval v s=0 := by
  have q : ∀s : State,decide (eval [.p] s=3)=true ↔ s=0 := by decide +kernel
  rw [fires,List.length_append,append,q]
  rfl

end Rule30.LampStop.Quint.Alarm
