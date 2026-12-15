import Rule30.CompassBellApertureWrite

/-!
A diagnostic run starts from a separate copy of the write row with
one sender site toggled. A one changed to zero delays the first alarm
three ticks. A zero changed to one brings the first alarm forward to
this group's assigned time, even on an otherwise silent input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated.Probe
open List (replicate)
open Train (stream)

theorem command (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    let c := atStep (source w) (5*i+1)
    c.phase.val=1 ∧ c.tape.head?=some b ∧
      (CTS.next c).tape=c.tape.tail++(if b then endBit else []) := by
  have q := scan (replicate i false) (payload (b::v))
  rw [List.length_replicate] at q
  have e : source (slot i b v)=start (payload (replicate i false)++payload (b::v)) := by
    rw [source,slot,payload,List.flatMap_append];rfl
  dsimp only
  rw [e,q.arrive]
  refine ⟨rfl,rfl,?_⟩
  cases b
  · rw [if_neg (by decide : ¬false=true),List.append_nil]
    rfl
  rfl

theorem writes (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    let c := atStep (source w) (5*i+1)
    c.phase.val=1 ∧ c.tape.head?=some (run (code.row w) (readTick i) (location w+3)) ∧
    run (code.row w) (readTick i) (location w)=false ∧
    (CTS.next c).tape=c.tape.tail++
      (if run (code.row w) (writeTick i) (location w) then endBit else []) := by
  obtain ⟨a,d,e⟩ := live i b v
  obtain ⟨p,h,w⟩ := command i b v
  dsimp only
  rw [a,e]
  exact ⟨p,h,d,w⟩

def flip (x : Row) (s : Int) : Row := fun j => if j=s then !(x j) else x j

def altered (w : Tape) : Tape := fun j => if j=5 then !(w j) else w j

def trial (w : Symbols) (i : Nat) := flip (run (code.row w) (writeTick i)) (location w)

private theorem change (u : Tape) (d : Nat) :
    flip (board 3 (Delay.line u d)) (12*↑d+5)=board 3 (Delay.line (altered u) d) := by
  funext j
  rw [flip,layers,layers,board,board]
  by_cases h : j=12*↑d+5
  · rw [if_pos h,if_neg (by omega),if_neg (by omega),altered,if_pos (by omega)]
  rw [if_neg h]
  split
  · rfl
  rw [altered,if_neg (by omega)]

private theorem ready (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    ∃ u, Matches u 9 (if b then 0x1c7 else 0xa7) ∧
      trial w i=board 3 (Delay.line u (w.length+1)) := by
  let w := slot i b v
  have h : Waiting 3 (stream w) (10*i+4) := fun j r => before i (b::v) j (by omega)
  let u := word 3 (stream w) (10*i+4)
  refine ⟨altered u,?_,?_⟩
  · have z : Matches u 9 (if b then 0x1e7 else 0x87) := (segments i b v).2
    have table : ∀ c : Bool, ∀ j : Fin 9,
        (if j.val=5 then !(if c then (0x1e7:Nat) else 0x87).testBit j
         else (if c then (0x1e7:Nat) else 0x87).testBit j)=
        (if c then (0x1c7:Nat) else 0xa7).testBit j := by decide +kernel
    intro j a
    rw [altered,z j a]
    exact table b ⟨j,a⟩
  dsimp only
  rw [trial,writeTick,show 30*i+12=3*(10*i+4) by omega,restored h,location,change]

private theorem soon {u : Tape} (h : Matches u 8 0xa7) : Begins 3 u 4 := by
  have a : Matches (word 3 u 1) 8 0xd7 :=
    h.step (by decide) (by decide) (by decide +kernel)
  have b : Matches (word 3 u 2) 8 0x4d :=
    a.step (by decide) (by decide) (by decide +kernel)
  have c : Matches (word 3 u 3) 7 0x32 :=
    b.step (by decide) (by decide) (by decide +kernel)
  have d : Matches (word 3 u 4) 4 0x4 :=
    c.step (by decide) (by decide) (by decide +kernel)
  constructor
  · intro i e
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl
    · rw [word,h.test (by decide)];decide
    · rw [a.test (by decide)];decide
    · rw [b.test (by decide)];decide
    rw [c.test (by decide)];decide
  rw [d.test (by decide)]
  decide

private theorem later {u : Tape} (h : Matches u 9 0x1c7) : Begins 3 u 5 := by
  have a : Matches (word 3 u 1) 8 0xa7 :=
    h.step (by decide) (by decide) (by decide +kernel)
  apply Begins.cons _ (soon a)
  rw [word,h.test (by decide)]
  decide

theorem diagnostic (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    FirstLit (trial w i) (due w i+(if b then 3 else 0)-writeTick i) := by
  obtain ⟨u,h,e⟩ := ready i b v
  dsimp only
  rw [e]
  cases b
  · have g := (Delay.delivers (soon (h.shorten (by decide))) ((slot i false v).length+1)).signal (by decide)
    rw [show due (slot i false v) i+(if false then 3 else 0)-writeTick i=
        3*(4+10*((slot i false v).length+1))+1 by simp [due,writeTick];omega]
    exact g
  have g := (Delay.delivers (later h) ((slot i true v).length+1)).signal (by decide)
  rw [show due (slot i true v) i+(if true then 3 else 0)-writeTick i=
      3*(5+10*((slot i true v).length+1))+1 by simp [due,writeTick];omega]
  exact g

theorem normal (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    (∀ t<due w i, ¬station.fires (run (code.row w) t)) ∧
    (station.fires (run (code.row w) (due w i)) ↔ b=true) := by
  cases b
  · let w := slot i false v
    have h : ∀ t≤due w i, ¬station.fires (run (code.row w) t) := by
      intro t ht
      rcases Generated.split v with ⟨n,rfl⟩|⟨j,u,rfl⟩
      · have e : w=replicate (i+(n+1)) false := by
          unfold w slot
          rw [←List.replicate_succ,List.replicate_append_replicate]
        rw [e]
        exact fun h => quiet _ ⟨t,h⟩
      have e : w=slot (i+(j+1)) true u := by
        unfold w slot
        rw [←List.cons_append,←List.replicate_succ,←List.append_assoc,
          List.replicate_append_replicate]
      rw [e] at ht ⊢
      apply (first (i+(j+1)) u).2.2
      unfold due slot at ht
      omega
    exact ⟨fun t a => h t (Nat.le_of_lt a),iff_of_false (h (due w i) (Nat.le_refl _)) (by decide)⟩
  exact ⟨(first i v).2.2,iff_of_true (first i v).2.1 rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated.Probe
