import Rule30.HiddenFollowPhaseScript

/-!
A delayed read after an arbitrary sequence of commands.
The initial and terminal readings are raw cells in command one.
-/
namespace Rule30.HiddenFollow.Phase.Script
open Ruler (frame)
open Tap (Core value start out delay)

def width : List Symbol → Nat
  | [] => 0
  | a::v => a.width+width v

def shift : List Symbol → Nat
  | [] => 0
  | a::v => a.shift+shift v

def dest (s : State) : List Symbol → State
  | [] => s
  | a::v => dest (a.dest s) v

def duration (s : State) : List Symbol → Nat
  | [] => 0
  | a::v => a.duration s+duration (a.dest s) v

def one := Symbol.bit true
def zero := Symbol.bit false

def Live (x : Row) (j : Int) (d : Bool) (v : List Symbol) :=
  Core x j d ∧ Deck x j 531 v

variable {x : Row} {j : Int} {s : State} {d : Bool} {u v : List Symbol}

theorem Deck.run (h : Deck x j s.phase (u++v)) (r : s.On x j) :
    (dest s u).On (frame x (duration s u)) (j-↑(width u)) ∧
    Deck (frame x (duration s u)) (j-↑(width u)) (dest s u).phase v := by
  induction u generalizing x j s with
  | nil => simpa [duration,width,dest,Ruler.origin] using And.intro r h
  | cons a u ih =>
    rw [List.cons_append,Deck] at h
    obtain ⟨e,f⟩ := h.1.go r
    have g := (h.2.wait f).rephase (a.cycle s)
    rw [duration,dest,width,Ruler.add,
      show j-↑(a.width+width u)=j-↑a.width-↑(width u) by omega]
    exact ih g e

theorem Deck.read (h : Deck x j s.phase (one::v)) (r : s.On x j) :
    Live (frame x (start s+1)) (j-1194) (value s) v := by
  rw [Deck] at h
  obtain ⟨_,w⟩ := h.1.go r
  have l : start s+1≤one.duration s := by cases s <;> decide
  have e := h.2.wait (t:=start s+1) (fun i g => w i (by omega))
  exact ⟨Tap.enter r h.1,e.rephase (by cases s <;> decide)⟩

theorem Live.read (h : Live x j d (u++one::v)) :
    Live (frame x (delay d+(duration (out d) u+(start (dest (out d) u)+1))))
      (j-↑(width u)-1194) (value (dest (out d) u)) v := by
  obtain ⟨z,e⟩ := h.1.exit
  have g := (h.2.wait e).rephase (q:=(out d).phase) (by cases d <;> decide)
  obtain ⟨a,b⟩ := g.run z
  rw [Ruler.add,Ruler.add]
  exact b.read a

end Rule30.HiddenFollow.Phase.Script
