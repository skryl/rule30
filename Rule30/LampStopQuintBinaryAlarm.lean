import Rule30.LampStopQuintReceiver
import Rule30.LampStopQuintBinaryPin

/-!
The first split of the binary entry words distinguishes states 1
and 4 from the other three. Either polarity can drive the same
absolute all-ticks detector. This consumes no extra instruction.
-/
namespace Rule30.LampStop.Quint.Binary.Alarm
open HiddenTile
open Ruler (frame)
open Restart (under Past)
open Borrow.Toggle (canonical)
open Register (detector)
open Grid.Revisit.PhaseCounter
open Receiver (inlet cap)
set_option Elab.async false
set_option maxHeartbeats 1600000

def flag (s : State) := decide (s=1 ∨ s=4)
def time (n : Nat) := 70*n+5
def port (d n : Nat) := Dock.port d+9+28*↑n

def endcap (d : Nat) (c : Bool) :=
  under (head 0).clock (Dock.port d) 4 (inlet (Dock.port d) c (Dock.terminal d))

theorem finite (d : Nat) (c : Bool) : Past (endcap d c) (cap d-20) := by
  have b := Receiver.bounded d
  rw [show cap d-20=cap d-4-4*↑(4:Nat) by omega]
  exact (Receiver.past d c).underneath (j:=Dock.port d) (by omega) _ _

def stock (d : Nat) (c : Bool) : List Bool → Row
  | [] => endcap d c
  | b :: v => pack (port d (v.length+1)) b 0 (stock d c v) 7

def board (d : Nat) (c : Bool) (v : List Bool) (s : State) :=
  view (port d v.length) s (stock d c v)

def row (v : List Bool) (s : State) (c : Bool) := board (time v.length) c v s

variable {x : Row} {d k : Nat} {c b : Bool} {u v : List Bool} {s : State}

theorem release (h : Fits x (Dock.port d+9) (view (Dock.port d+9) s (endcap d c))) :
    (∀i,i<Dock.port d → run x 5 i=Dock.terminal d i) ∧
      run x 5 (Dock.port d)=(c ^^ flag s) := by
  let p := Dock.port d
  have g : Strip x (p+9-13) 14 (head s).bits := by
    intro i l
    change x (Dock.port d+9-13+↑i)=_
    rw [h _ (by omega),view,if_neg (by omega),if_pos (by omega),
      show (Dock.port d+9-13+↑i-(Dock.port d+9-13)).toNat=i by omega]
  have r : Good (head s) := verified 7 (by decide) (by decide) false s
  have a := r x (p+9) g
  have h' : ∀i,i<p → run x 4 i=inlet p c (Dock.terminal d) i := by
    apply Receiver.restore (a:=(head 0).clock)
    · intro i l
      change i<Dock.port d-↑(4:Nat) at l
      rw [h _ (by omega),view,if_pos (by omega)]
      rfl
    intro t l
    obtain ⟨q,z,e⟩ := a t (by omega)
    have k : ∀i : State, ∀r : Fin 4,(head i).clock r.val=(head 0).clock r.val := by
      decide +kernel
    rw [show p+9-13=p-↑(4:Nat) by omega] at z
    exact ⟨q,z,e.trans (k s ⟨t,l⟩)⟩
  obtain ⟨q,z,e⟩ := a 4 (by decide)
  have l : ∀r : State, ∀q : Fin 4, canonical q.val=(head r).clock 4 →
      q.val.testBit 0=false ∧ q.val.testBit 1=flag r := by decide +kernel
  have o := z 0 (by decide)
  have i := z 1 (by decide)
  rw [frame,show p+9-13+↑(0:Nat)+↑(4:Nat)=p by omega,(l s q e).1] at o
  rw [frame,show p+9-13+↑(1:Nat)+↑(4:Nat)=p+1 by omega,(l s q e).2] at i
  have v : Fits (run x 4) p (inlet p c (Dock.terminal d)) := by
    intro j b
    by_cases w : j=p
    · rw [w,o,inlet,if_pos rfl]
    exact h' j (by omega)
  have f := Receiver.beacon v
  rw [i] at f
  rw [show 5=4+1 by decide,run_add]
  exact f

theorem one (h : Fits x (port d (b :: v).length) (board d c (b :: v) s)) :
    Fits (run x 70) (port d v.length) (board d c v (advance b s)) := by
  let j := port d (v.length+1)
  have z : Fits x j (pack j b s (stock d c v) 7) := by
    intro i l
    rw [h _ l,board,view,stock,List.length_cons]
    split
    · rename_i e
      rw [pack,pack]
      exact first b s j _ _ (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
        (fix (j-4) b b 0 s _ 6 (by decide)) i e
    · rename_i e
      rw [pack,plant,if_neg e,if_pos l]
      rfl
  have w := through z (k:=7) (by decide) (by decide)
  rw [show j-4*↑(7:Nat)=port d v.length by unfold j port;omega] at w
  exact w

theorem run_prefix (h : Fits x (port d (u ++ v).length) (board d c (u ++ v) s)) :
    Fits (run x (70*u.length)) (port d v.length) (board d c v (eval u s)) := by
  induction u generalizing x s with
  | nil => simpa [eval,run] using h
  | cons b u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval]
    exact ih (one h)

theorem signal (h : Fits x (port d v.length) (board d c v s))
    (l : k+time v.length=d) (t : Nat) :
    detector.fires (run x t) ↔ t+k=Dock.date d ∧ flag (eval v s)=c := by
  have h' : Fits x (port d (v ++ []).length) (board d c (v ++ []) s) := by
    rw [List.append_nil];exact h
  have r := run_prefix h'
  rw [board,stock,show port d [].length=Dock.port d+9 by simp [port]] at r
  have a := release r
  have e : d-k=70*v.length+5 := by unfold time at l;omega
  rw [←run_add,←e] at a
  rw [Sentry.reached (k:=k) (d:=d) (by omega) a.1,a.2]
  cases c <;> cases flag (eval v s) <;> simp

theorem fires (v : List Bool) (s : State) (c : Bool) (t : Nat) :
    detector.fires (run (row v s c) t) ↔
      t=Dock.date (time v.length) ∧ flag (eval v s)=c :=
  signal (x:=row v s c) (s:=s) (c:=c) (v:=v) (d:=time v.length) (k:=0)
    (fun _ _ => rfl) (by omega) t

end Rule30.LampStop.Quint.Binary.Alarm
