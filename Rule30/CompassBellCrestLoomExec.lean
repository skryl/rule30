import Rule30.CompassBellCrestLoomPass

/-!
The public depth is written as empty eight-command groups.
Those groups vanish in the first pass. No later pass consults
the depth to produce the next source comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def blank := List.replicate 8 false
def label : Nat → Word
  | 0 => []
  | h+1 => blank++label h

def seed (h : Nat) (xs : Data) := label h++tape h xs [true]
def plan (h : Nat) (xs : Data) := wait h++trace h xs 1
def Grows (w : Word) := ∀n,∃k≥n,∃v,Trip w k v ∧ n<v.length
def Result (w : Word) (u : Letters) :=
  (Flat u ∧ Grows w) ∨ ∃ k b,Event u k b ∧ First w (8*k+5)

variable {h n : Nat} {u v : Word} {a b : Letters}

theorem labelSize (h : Nat) : (label h).length=8*h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [label,List.length_append,ih,show blank.length=8 from rfl];omega

theorem blankTrip (u : Word) : Trip (blank++u) 8 u := by
  refine ⟨?_,?_⟩
  · simp [state,blank,iterateSource,initial,CTS.initial,List.replicate_succ,CTS.next]
    decide
  intro i l g
  have z := g.2
  have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Bool.false_ne_true (Option.some.inj z)

theorem header (h : Nat) (u : Word) : Trip (label h++u) (8*h) u := by
  induction h with
  | zero => exact ⟨rfl,fun _ l => by omega⟩
  | succ h ih =>
    rw [label,List.append_assoc,show 8*(h+1)=8+8*h by omega]
    exact (blankTrip _).join ih

theorem Result.prepend (e : Result v b) (p : Trip u (8*a.length) v) (q : Flat a) :
    Result u (a++b) := by
  rcases e with ⟨f,g⟩|⟨k,z,r,s⟩
  · left
    refine ⟨q.join f,?_⟩
    intro n
    obtain ⟨j,l,x,c,d⟩ := g n
    exact ⟨_,by omega,_,p.join c,d⟩
  right
  refine ⟨_,_,r.prepend q,?_⟩
  rw [show 8*(a.length+k)+5=8*a.length+(8*k+5) by omega]
  exact p.arrive s

theorem result (h : Nat) (xs : Data) (u : Word) (e : 0<u.length) :
    Result (tape h xs u) (trace h xs u.length) := by
  induction h generalizing xs u with
  | zero =>
    left
    refine ⟨fun _ l => by contradiction,?_⟩
    intro n
    obtain ⟨k,l,v,g,p⟩ := finish xs u e n
    exact ⟨_,l,_,g,by rw [tapeSize];omega⟩
  | succ h ih =>
    rw [trace]
    rcases inspect h xs with ⟨l,g⟩|⟨k,b,f,c⟩
    · have w := ih (down xs) (Split.grow u) (by rw [Split.growth];omega)
      rw [Split.growth] at w
      refine w.prepend ?_ (g.join (idleFlat _))
      rw [List.length_append,batchSize,wait,List.length_replicate]
      exact again h l u
    exact .inr ⟨_,_,(f.append _).append _,(c.append _).first⟩

theorem source (h : Nat) (xs : Data) : Result (seed h xs) (plan h xs) := by
  refine (result h xs [true] (by decide)).prepend ?_ (idleFlat h)
  rw [wait,List.length_replicate]
  exact header h _

theorem Grows.silent (e : Grows u) : Silent u := by
  intro j
  obtain ⟨k,l,v,p,_⟩ := e (j+1)
  exact p.2 j (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
