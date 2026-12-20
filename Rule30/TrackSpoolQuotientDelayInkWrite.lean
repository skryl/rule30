import Rule30.TrackSpoolQuotientDelayInkTape

/-!
A distributed queue with two initially empty end slots. Each new 1
occupies the next empty slot. This is a statement directly about the
cells of the orbit, with no decoding of the original pulse time.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def tail (n : Nat) (x : Row) : Word := List.ofFn fun i : Fin n => x (loc i.val)
def readIn (n : Nat) (x : Row) : Word := x 8::x (-5)::tail n x
def readOut (n : Nat) (x : Row) : Word :=
  tail n x ++ [x (-10),x (-6)].takeWhile id
def request (e : Bool) : Word := if e then [true] else []

variable {x : Row} {a b : Bool} {w : Word}

theorem extract (s : Keeps x w) : tail w.length x=w := by
  apply List.ext_getElem (by rw [tail,List.length_ofFn])
  intro i _ l
  simp only [tail,List.getElem_ofFn]
  exact s i l

theorem horizontal (g : Guard x w) (h : Keeps x w) (i : Nat) (r : i≤13) :
    Keeps (frame x i) w := by
  intro k l
  have v (d : Nat) (b : d+2*i≤26) :
      frame x i (loc k+↑d)=x (loc k+↑d) := by
    clear r
    induction i generalizing d with
    | zero => rw [Ruler.origin]
    | succ i ih =>
      rw [HiddenTile.advance,show loc k+↑d+1=loc k+↑(d+1:Nat) by omega,
        show loc k+↑d+2=loc k+↑(d+2:Nat) by omega,ih d (by omega),ih (d+1) (by omega),
        ih (d+2) (by omega),g k l (d+1) (by omega) (by omega),g k l (d+2) (by omega) (by omega)]
      simp [localRule]
  simpa using (v 0 (by omega)).trans (by simpa using h k l : x (loc k+↑(0:Nat))=w[k])

theorem contents (h : Keeps x w) (z : Written x a b) :
    readOut w.length x=w++request a++request b := by
  rw [readOut,extract h,z.1,z.2,List.append_assoc]
  cases a <;> cases b <;> rfl

theorem intervention (h : Strip x (-10) 37 (header a b))
    (s : Keeps x w) (g : Guard x w) (e f : Bool) :
    let y := alter x e f
    readIn w.length y=e::f::w ∧
    (∀r≤13,Keeps (frame y r) w) ∧
    Written (frame y 13) e f ∧ readOut w.length (frame y 13)=w++request e++request f := by
  have u : Keeps (alter x e f) w := by
    intro i l
    have a : loc i< -36 := far i
    rw [alter,put,if_neg (by omega),put,if_neg (by omega)]
    exact s i l
  have v : Guard (alter x e f) w := by
    intro i l k p m
    have a : loc i< -36 := far i
    rw [alter,put,if_neg (by omega),put,if_neg (by omega)]
    exact g i l k p m
  have z := causal h e f
  refine ⟨?_,horizontal v u,z,contents (horizontal v u 13 (by decide)) z⟩
  dsimp only
  rw [readIn,extract u]
  simp [alter,put]

theorem write (a b : Bool) (w : Word) :
    let x := pulse a b w
    let y := frame (source a b w) (date a b w+13)
    x (-10)=false ∧ x (-6)=false ∧ readIn w.length x=a::b::w ∧
    (∀r≤13,Keeps (frame x r) w) ∧ Written y a b ∧
    readOut w.length y=w++request a++request b := by
  obtain ⟨u,h,g⟩ := entered a b w
  obtain ⟨e,f,p,q⟩ := setup u
  have z := normal u
  dsimp only
  rw [Ruler.add]
  exact ⟨p,q,by rw [readIn,e,f,extract h],horizontal g h,z,
    contents (horizontal g h 13 (by decide)) z⟩

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
