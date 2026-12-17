import Rule30.PentaTollSwiftWakeClosed

/-!
Turn an arbitrary input word into a transmitted word. Each digit uses
two closed turns. The first half-adder makes NAND and XOR. Its two
results are the inputs of a second half-adder. The second turn also
passes the carry and takes exactly one new literal input digit.
Neither the program nor the initial data contain any computed sums.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Chart (Pair)
open Bounce.Pulse (gate5)
open Bounce.Pulse.Ripple (flagContacts)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def bit (w : List Bool) (j : Nat) := w[j]?.getD false
def carry (w : List Bool) : Nat → Bool
  | 0 => true
  | j+1 => carry w j && bit w j

def sum (w : List Bool) (j : Nat) := carry w j ^^ bit w j
def nand (w : List Bool) (j : Nat) := !(carry w (j+1))
def send (j : Nat) := 139074*j
def take (j : Nat) := send j+69537

def command (w : List Bool) (k : Nat) (s : Pair) : Pair :=
  if k%2=0 then (!(s.1 && s.2),s.1 ^^ s.2)
  else (!s.1,bit w (k/2+1))

def dest (w : List Bool) (k : Nat) (s : Pair) := Key.burst.addr (command w k s)
def program (w : List Bool) : Toll.Program := fun k => Key.burst.slot (dest w k)

def pair (w : List Bool) (k : Nat) : Pair :=
  if k%2=0 then (carry w (k/2),bit w (k/2))
  else (nand w (k/2),sum w (k/2))

def state (w : List Bool) (k : Nat) := Key.burst.addr (pair w k)
def initial (w : List Bool) := Toll.row (program w) (state w 0)

theorem even (w : List Bool) (j : Nat) : pair w (2*j)=(carry w j,bit w j) := by
  rw [pair,if_pos (by omega),show 2*j/2=j by omega]

theorem odd (w : List Bool) (j : Nat) : pair w (2*j+1)=(nand w j,sum w j) := by
  rw [pair,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem next (w : List Bool) (k : Nat) : command w k (pair w k)=pair w (k+1) := by
  obtain ⟨j,h⟩ : ∃ j,k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  rcases h with rfl|rfl
  · rw [even,odd,command,if_pos (by omega)]
    rfl
  rw [odd,show 2*j+1+1=2*(j+1) by omega,even,command,if_neg (by omega),
    show (2*j+1)/2=j by omega,nand]
  simp

theorem runs (w : List Bool) : Toll.Runs (program w) 0 (state w) := by
  intro k
  rw [Nat.zero_add]
  intro x y h
  have u := Key.burst.carries (dest w k) (pair w k) h
  rw [dest,next] at u
  exact u

theorem ready (w : List Bool) (k : Nat) :
    Toll.Ready (run (initial w) (69537*k)) (program w) k (state w k) := by
  have u := (Toll.seed (program w) (state w 0)).after (runs w) k
  rwa [Nat.zero_add] at u

theorem measured (w : List Bool) (k : Nat) :
    let t := 69537*k
    let p := pair w k
    run (initial w) t 5=p.1 ∧ run (initial w) t 4=p.2 ∧
    run (initial w) (t+1) 5=(!(p.1 && p.2)) ∧
    run (initial w) (t+2) 5=(p.1 ^^ p.2) ∧
    run (initial w) (t+1) 2=(p.1 && p.2) ∧ run (initial w) (t+2) 3=(!p.1) := by
  let z := run (initial w) (69537*k)
  let p := pair w k
  have u : Five.Held z (Dense.load Key.burst.list
      (Key.burst.endTape (dest w k) (Toll.gate (Toll.flight (Toll.supply (program w) (k+1))))))
      (Key.burst.addr (p.1,p.2)) := (ready w k).installed
  rw [Key.list,Five.Device.tape_append] at u
  have a := EyeLatch.read (q:=p.1) (b:=p.2) (ready w k)
  have f := flagContacts u
  dsimp only
  simp only [run_add]
  exact ⟨a.2.1,a.1,(gate5 u).1,(gate5 u).2,f.1,f.2.1⟩

theorem outgoing (w : List Bool) (j : Nat) :
    let x := initial w
    run x (send j) 5=carry w j ∧ run x (send j) 4=bit w j ∧
    run x (send j+1) 5=nand w j ∧ run x (send j+2) 5=sum w j ∧
    run x (send j+1) 2=carry w (j+1) := by
  have h := measured w (2*j)
  dsimp only at h
  rw [even,show 69537*(2*j)=send j by unfold send;omega] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem incoming (w : List Bool) (j : Nat) :
    let x := initial w
    run x (take j) 5=nand w j ∧ run x (take j) 4=sum w j ∧
    run x (take j+1) 5=(!sum w j) ∧
    run x (take j+2) 5=(!(carry w j || bit w j)) ∧
    run x (take j+2) 3=carry w (j+1) := by
  have h := measured w (2*j+1)
  dsimp only at h
  rw [odd,show 69537*(2*j+1)=take j by unfold take send;omega] at h
  dsimp only
  refine ⟨h.1,h.2.1,h.2.2.1.trans ?_,h.2.2.2.1.trans ?_,h.2.2.2.2.2.trans ?_⟩
  · rw [nand,sum,carry]
    cases carry w j <;> cases bit w j <;> rfl
  · rw [nand,sum,carry]
    cases carry w j <;> cases bit w j <;> rfl
  exact Bool.not_not _

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
