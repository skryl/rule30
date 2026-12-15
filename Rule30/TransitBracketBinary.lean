import Rule30.TransitBracketSharp
import Rule30.CompassQueueAlarmCode

/-!
The one-symbol reproducing Queue. An emptying input is bracketed
by two nonemptying inputs exactly 2,048 preparation ticks apart.
Every bracket around every emptying input is at least that wide.
-/
namespace Rule30.Transit.Bracket.Binary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (repeatOne stamp body)
open Queue.Alarm (seed stamped)
open CTS (Config next initial halted)

def empties (w : Word) := Halts next halted (initial repeatOne w)

def board : Bracket.Plan Word where
  seed := seed
  edge := ⟨0,(Queue.panel repeatOne).e.start⟩
  age := stamp repeatOne
  row := (Queue.code repeatOne).row
  prepared := by intro w; rw [Queue.encoded,Queue.prepared]; rfl
  positive := empties

theorem stops (w : Word) : empties w ↔ true ∉ w := by
  refine ⟨fun e h => Queue.Alarm.nonempty h e,?_⟩
  intro u
  have g (v : Word) (a : true ∉ v) (q : Fin repeatOne.size) :
      Halts next halted (⟨q,v⟩ : Config repeatOne) := by
    induction v generalizing q with
    | nil => exact ⟨0,rfl⟩
    | cons b v ih =>
      cases b
      · obtain ⟨k,h⟩ := ih (by simpa using a) ⟨(q.val+1)%repeatOne.size,Nat.mod_lt _ repeatOne.positive⟩
        exact ⟨k+1,h⟩
      exact False.elim (a (by simp))
  exact g w u ⟨0,repeatOne.positive⟩

theorem four {w : Word} (h : true ∉ w) : body w%4=0 := by
  cases w with
  | nil => rfl
  | cons b v => cases b <;> simp_all [body] <;> omega

theorem earlier (x y : Word) (a : true ∈ x) (b : true ∉ y) (e : body x≤body y) :
    body x+30≤body y := by
  induction x generalizing y with
  | nil => simp at a
  | cons c x ih =>
    cases y with
    | nil => rw [body,body] at e;omega
    | cons d y =>
      cases d with
      | true => simp at b
      | false =>
        have v : true ∉ y := by simpa using b
        rw [body,body,show false.toNat=0 from rfl] at e ⊢
        by_cases f : true ∈ x
        · have := ih y f v (by omega)
          cases c <;> simp [Bool.toNat] <;> omega
        have := four f
        have := four v
        have p : c=true := by simpa [f] using a
        rw [p] at e ⊢
        rw [show true.toNat=1 from rfl] at e ⊢
        omega

theorem range (x y z : Word) (a : ¬empties x) (b : empties y) (c : ¬empties z)
    (l : stamp repeatOne x≤stamp repeatOne y) (r : stamp repeatOne y≤stamp repeatOne z) :
    stamp repeatOne x+2048≤stamp repeatOne z := by
  simp [stops] at a b c
  simp only [stamped] at l r ⊢
  have g := earlier x y a b (by omega)
  have j := Queue.twice y
  have k := Queue.twice z
  by_cases u : body z≤body y
  · have := earlier z y c b u;omega
  omega

theorem bound {m L : Nat} (h : board.bracket m L) : 2048≤L := by
  obtain ⟨x,y,z,a,b,c,l,r,g,_⟩ := h
  have v : board.age x+2048≤board.age z := range x y z a b c l r
  omega

theorem fixed {m : Nat} (h : m ∣ 128) : board.bracket m 2048 := by
  have a : board.age [true]=449 := (stamped _).trans rfl
  have b : board.age [false,false]=2369 := (stamped _).trans rfl
  have c : board.age [true,false]=2497 := (stamped _).trans rfl
  refine ⟨[true],[false,false],[true,false],Queue.diverges,Queue.finishes,
    Queue.Alarm.nonempty (by decide),?_⟩
  rw [a,b,c]
  have u {i j : Nat} (v : i%128=j%128) : i%m=j%m := by
    rw [←Nat.mod_mod_of_dvd _ h,v,Nat.mod_mod_of_dvd _ h]
  exact ⟨by decide,by decide,by decide,u (by decide),u (by decide)⟩

theorem exactSpeed {p q m : Nat} (h : m ∣ 128) (pos : 0<q) (right : q≤p) :
    board.ray p q m ↔ p<2048*q :=
  Plan.threshold pos right (fixed h) bound

end Rule30.Transit.Bracket.Binary
