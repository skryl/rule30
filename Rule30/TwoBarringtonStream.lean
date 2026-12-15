import Rule30.TwoBarringtonLiteral

/-!
A whole sequence of Boolean questions on one initial tape. Each
answer is a raw Rule 30 cell at a fixed time and place independent
of the assignment. An inverse program restores state 2 after each
question, irrespective of the answer.
-/
namespace Rule30.Two.Barrington.Stream
open Feedback.Five Feedback.Five.Serial
open Pulse.Five (Formula)
open Recurrent
variable {α : Type}

def ask (f : Formula α) : Script α := .high::compile f .a false
def undo (f : Formula α) : Script α := compile f .ai false++[.high]

def history (f : Nat → Formula α) : Nat → Script α
  | 0 => []
  | n+1 => history f n++ask (f n)++undo (f n)

def through (f : Nat → Formula α) (n : Nat) := history f n++ask (f n)
def count (f : Nat → Formula α) (n : Nat) := (through f n).length

theorem ask_ok (f : Formula α) (v : α → Bool) :
    runPins v (ask f) 2=if f.eval v then 0 else 4 := by
  change runPins v (compile f .a false) 4=_
  rw [correct,Bool.xor_false]
  cases f.eval v <;> rfl

theorem reset (f : Formula α) (v : α → Bool) :
    runPins v (undo f) (runPins v (ask f) 2)=2 := by
  change runPins v (undo f) (runPins v (compile f .a false) 4)=_
  rw [undo,join,correct,correct,Bool.xor_false]
  cases f.eval v <;> rfl

theorem returned (f : Nat → Formula α) (v : α → Bool) (n : Nat) :
    runPins v (history f n) 2=2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,join,join,ih,reset]

theorem answer (f : Nat → Formula α) (v : α → Bool) (n : Nat) :
    runPins v (through f n) 2=if (f n).eval v then 0 else 4 := by
  rw [through,join,returned,ask_ok]

theorem sizes (f : Nat → Formula α) (n : Nat) :
    (history f n).length<count f n ∧ count f n<(history f (n+1)).length := by
  simp [history,count,through,ask,undo]

theorem later (f : Nat → Formula α) {n m : Nat} (h : n≤m) :
    ∃ v, history f m=history f n++v := by
  induction m with
  | zero => rw [show n=0 by omega];exact ⟨[],by simp⟩
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e];exact ⟨[],by simp⟩
    obtain ⟨v,a⟩ := ih (by omega)
    exact ⟨v++ask (f m)++undo (f m),by rw [history,a];simp [List.append_assoc]⟩

theorem bound (f : Nat → Formula α) (n : Nat) : n≤(history f n).length := by
  induction n with
  | zero => omega
  | succ n ih => have h := sizes f n;omega

def pin (f : Nat → Formula α) (k : Nat) := (history f (k+1))[k]?.getD .low

private theorem stable (f : Nat → Formula α) {n k : Nat} (h : k<(history f n).length) :
    pin f k=(history f n)[k]?.getD .low := by
  unfold pin
  rcases Nat.le_total n (k+1) with a|a
  · obtain ⟨v,e⟩ := later f a
    rw [e,List.getElem?_append_left h]
  obtain ⟨v,e⟩ := later f a
  rw [e,List.getElem?_append_left (by have b := bound f (k+1);omega)]

def feed (f : Nat → Formula α) (v : α → Bool) : Input := fun k => read v (pin f k)

theorem aligned (f : Nat → Formula α) (v : α → Bool) (n : Nat) :
    words (feed f v) (count f n)=(through f n).map (read v) := by
  rw [← Literal.prefix_eq]
  unfold words count
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have h : k<(history f (n+1)).length := Nat.lt_trans hk (sizes f n).2
  rw [feed,stable f h,history,show history f n++ask (f n)=through f n by rfl,
    List.getElem?_append_left hk]
  rfl

def row (f : Nat → Formula α) (v : α → Bool) := Serial.start (feed f v) 2

def tick (f : Nat → Formula α) (n : Nat) := 39*position (count f n)
def place (f : Nat → Formula α) (n : Nat) : Int := 2-18*↑(position (count f n))

theorem positive (f : Nat → Formula α) (v : α → Bool) (k : Nat) :
    row f v (Serial.site (position k))=read v (pin f k) := by
  rw [row,Serial.start,if_pos (by unfold Serial.site;omega),Serial.positive];rfl

theorem projected (f : Nat → Formula α) (v : α → Bool) (i : Int) (h : i<0) :
    row f v i=(Dwell.profile i ^^ (Serial.mask i && read v (pin f (index i)))) := by
  rw [row,Serial.start,if_pos h];rfl

theorem advancing (f : Nat → Formula α) (n : Nat) : tick f n<tick f (n+1) := by
  have h := sizes f n
  have k := sizes f (n+1)
  have e := monotone (by omega : count f n+1≤count f (n+1))
  have t := progress (count f n)
  unfold tick
  omega

theorem sample (f : Nat → Formula α) (v : α → Bool) (n : Nat) :
    Rule30.run (row f v) (tick f n) (place f n)=(f n).eval v := by
  have q := (visit (feed f v) 2 (count f n)).2
  have s : eval ((through f n).map (read v)) 2=if (f n).eval v then 0 else 4 :=
    answer f v n
  rw [aligned,s] at q
  have a := (q 2 (by decide)).symm
  have e (b : Bool) : (packet (if b then 0 else 4)).testBit 2=b := by cases b <;> rfl
  rw [e,frame,show 13*(3*position (count f n))=tick f n by unfold tick;omega,
    show 0+↑(2:Nat)-6*↑(3*position (count f n):Nat)=place f n by unfold place;omega] at a
  exact a

end Rule30.Two.Barrington.Stream
