import Rule30.PentaTollSwiftWakeFullInput

/-!
Single-cell sensitivity of the stored answer. Reverse the carry
on ray 27 at one return. The next local output is reversed. Two
ticks later the thirty-cell prefix agrees exactly with a run whose
answer has the same carry and a zero sum bit. This agreement
persists. No such reverse operation is used by the adder itself.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

def change (a b c : Bool) (n : Nat) := Stream.flip (ray (seed a b c) (time n)) 27

def clearInput (a b c : Bool) : Bool × Bool × Bool :=
  if sum a b c then (carry a b c,carry a b c,false) else (a,b,c)

def reference (a b c : Bool) :=
  let q := clearInput a b c
  seed q.1 q.2.1 q.2.2

def state (a b c : Bool) := iterate (start a b c) 34

theorem single (a b c : Bool) (n : Nat) :
    change a b c n 27= !carry a b c ∧
    ∀ j,j≠27 → change a b c n j=ray (seed a b c) (time n) j :=
  ⟨by rw [change,Stream.flip,if_pos rfl,(output a b c n).1],(Stream.single _ _).2⟩

theorem reversed (a b c : Bool) (n : Nat) :
    ray (change a b c n) 1 29≠ray (seed a b c) (time n+1) 29 := by
  obtain ⟨l,g⟩ := single a b c n
  obtain ⟨_,z,r⟩ := output a b c n
  rw [joined,show 1=0+1 by rfl,advance,
    show ray (change a b c n) 0=change a b c n by funext i;simp [ray,run],
    show (29:Int)-2=27 by decide,show (29:Int)-1=28 by decide,l,
    g 28 (by decide),g 29 (by decide),z,r]
  simp [localRule]

theorem repeated (a b c : Bool) (n : Nat) :
    Prefix (ray (seed a b c) (time n)) (state a b c) := by
  intro j h
  rw [time,((period a b c).later (t:=34) (by decide)).times n _ (by omega)]
  exact exact a b c 34 j h

theorem changedPrefix (a b c : Bool) (n : Nat) :
    Prefix (change a b c n) (state a b c ^^^ 2^27) := by
  intro j l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,repeated a b c n j l,change,Stream.flip]
  by_cases e : j=27
  · subst j;simp
  simp [e,Ne.symm e,show (↑j:Int)≠27 by omega]

theorem changedRoot (a b c : Bool) (n : Nat) : Root (change a b c n) := by
  have u := (root a b c).after (time n)
  constructor
  · intro j l;rw [(single a b c n).2 j (by omega),u.blank j l]
  rw [(single a b c n).2 0 (by decide),u.high]

theorem reset (a b c : Bool) (n : Nat) :
    Agree 29 (ray (change a b c n) 2) (ray (reference a b c) (time n+2)) := by
  let q := clearInput a b c
  have eq : ∀ a b c : Bool,
      let d := clearInput a b c
      iterate (state a b c ^^^ 2^27) 2 % 2^30=
        iterate (state d.1 d.2.1 d.2.2) 2 % 2^30 := by decide +kernel
  have h := truncate (follows (changedRoot a b c n) (changedPrefix a b c n) 2)
  have g := truncate (follows ((root q.1 q.2.1 q.2.2).after (time n))
    (repeated q.1 q.2.1 q.2.2 n) 2)
  rw [eq a b c] at h
  rw [←Carrier.add] at g
  exact matchPrefix ((changedRoot a b c n).after _)
    ((root q.1 q.2.1 q.2.2).after _) h g

theorem preserved (a b c : Bool) (n d : Nat) (l : 2≤d) :
    Agree 29 (ray (change a b c n) d) (ray (reference a b c) (time n+d)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Carrier.add,←Nat.add_assoc,Carrier.add (reference _ _ _) (time n+2) r]
  exact (reset a b c n).after r

theorem cleared (a b c : Bool) (n m : Nat) :
    let x := ray (change a b c n) (8*(m+1))
    x 27=carry a b c ∧ x 28=false ∧ x 29=false := by
  let q := clearInput a b c
  have e : ∀ a b c : Bool,
      let d := clearInput a b c
      carry d.1 d.2.1 d.2.2=carry a b c ∧ sum d.1 d.2.1 d.2.2=false := by decide +kernel
  have v := preserved a b c n (8*(m+1)) (by omega)
  rw [show time n+8*(m+1)=time (n+(m+1)) by unfold time;omega] at v
  obtain ⟨h,u,r⟩ := output q.1 q.2.1 q.2.2 (n+(m+1))
  dsimp only
  rw [v 27 (by decide),v 28 (by decide),v 29 (by decide)]
  exact ⟨h.trans (e a b c).1,u,r.trans (e a b c).2⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
