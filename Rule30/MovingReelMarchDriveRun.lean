import Rule30.MovingReelMarchDrive

/-!
One pass with a 13-bit record. The checker advances all possible
eastern continuations, merging identical prefixes after each tick.
The western field is restored independently of the record.
-/
namespace Rule30.MovingReel.March.Drive
open Center (driven)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)

def advance (c : Command) (t x : Nat) :=
  [driven x (c.left.testBit t)%2^26,
   driven (x+2^26) (c.left.testBit t)%2^26]

def verify (c : Command) (accept : Nat → Bool) (t : Nat) : Nat → List Nat → Bool
  | 0,s => s.all (fun x=>accept (x%8192))
  | n+1,s =>
    (c.left.testBit t || s.all (fun x=>x.testBit 0 == c.low.testBit t)) &&
    verify c accept (t+1) n (s.flatMap (advance c t)).eraseDups

abbrev Test (c : Command) (w : Nat) (accept : Nat → Bool) :=
  verify c accept 0 26 [c.arm%8192+8192*w]=true

abbrev Good (c : Command) (w v : Nat) := Test c w (fun x=>x == v)

def Inside (c : Command) (accept : Nat → Bool) (x : Row) (t : Nat) :=
  ∃s,word x (-13) 26∈s ∧ verify c accept t (26-t) s=true

variable {p : Program} {z : Row} {c : Command} {t w v : Nat} {accept : Nat → Bool}

theorem Inside.next (l : t<26) (h : Inside c accept z t) (e : z (-14)=c.left.testBit t) :
    (c.left.testBit t=true ∨ z (-13)=c.low.testBit t) ∧ Inside c accept (step z) (t+1) := by
  obtain ⟨s,g,d⟩ := h
  rw [show 26-t=26-(t+1)+1 by omega,verify,Bool.and_eq_true] at d
  refine ⟨?_,_,?_,d.2⟩
  · rcases Bool.or_eq_true_iff.mp d.1 with m|m
    · exact .inl m
    have a := List.all_eq_true.mp m _ g
    rw [beq_iff_eq,Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at a
    exact .inr a
  rw [show (-13:Int)= -14+1 by decide,Center.Masks.word_next,e]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,g,?_⟩
  rw [show (-14:Int)+1= -13 by decide]
  rcases extend z (-13) 26 with a|a <;> simp only [a,advance,List.mem_cons] <;> simp

theorem Inside.finish (h : Inside c accept z 26) :
    accept (word (view z (-13)) 0 13)=true := by
  obtain ⟨s,g,d⟩ := h
  rw [Nat.sub_self,verify] at d
  have a := List.all_eq_true.mp d _ g
  rw [show 8192=2^13 by decide,cropped _ _ _ _ (by decide)] at a
  rw [Center.words_equal (y:=z) (b:= -13) (fun i _=>by simp [view])]
  exact a

theorem travel (e : p 0=some c) (b : West z p) (f : word z 0 13=w) (g : Test c w accept) :
    West (view (run z 26) (-13)) (rest p) ∧
      ∀t≤26,Inside c accept (run z t) t ∧ (t<26 → run z t (-14)=c.left.testBit t) := by
  apply pass e b (Inside c accept) _ (fun l h u=>h.next l u)
  intro a
  refine ⟨[c.arm%8192+8192*w],?_,g⟩
  rw [List.mem_singleton,show 26=13+13 by decide,joined,a,
    show (-13:Int)+↑(13:Nat)=0 by decide,f]

theorem runTest (e : p 0=some c) (b : West z p) (f : word z 0 13=w) (g : Test c w accept) :
    West (view (run z 26) (-13)) (rest p) ∧ accept (word (view (run z 26) (-13)) 0 13)=true := by
  have h := travel e b f g
  exact ⟨h.1,(h.2 26 (by decide)).1.finish⟩

theorem runOnce (e : p 0=some c) (b : West z p) (f : word z 0 13=w) (g : Good c w v) :
    West (view (run z 26) (-13)) (rest p) ∧ word (view (run z 26) (-13)) 0 13=v := by
  have h := runTest e b f g
  exact ⟨h.1,eq_of_beq h.2⟩

end Rule30.MovingReel.March.Drive
