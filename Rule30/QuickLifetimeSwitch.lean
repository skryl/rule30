import Rule30.QuickLifetimeCue

/-!
The next cue depends on the current cue and the single command
bit at site 8. Leaving that bit unchanged alternates the cues on
a 3-plus-27 tick loop. Replacing it can produce either of two
other delays. All four cases return to the same invariant.
-/
namespace Rule30.Quick.Seven.Life
open Lifetime (Box InBox states ground cmd Stored Witness Pass)
open Decade (packed)

def write (u : Row) (b : Bool) : Row := fun i => if i=8 then b else u i

theorem unchanged (u : Row) : write u (u 8)=u := by
  funext i
  rw [write]
  split <;> simp_all

abbrev Spin (s d : Box) (r : Nat) :=
  ∀ i : Fin s.size, Witness d (s.get i.val ^^^ 128) r i.val

private theorem invert {x : Nat} {s d : Box} {r : Nat} (h : InBox x s)
    (p : Spin s d r) : InBox (x ^^^ 128) d := by
  obtain ⟨i,e⟩ := h
  have a : Agree (x ^^^ 128) ((x%65536) ^^^ 128) 16 := by
    intro j l
    rw [Nat.testBit_xor,Nat.testBit_xor,Agree.truncate x 16 j l]
  refine ⟨⟨_,(p i).1⟩,(Twenty.equal_mod a).trans ?_⟩
  rw [e]
  exact (p i).2

private theorem flip (r : Decade.Rail) (x : Nat) :
    write (packed r x) (!(packed r x 8))=packed r (x ^^^ 128) := by
  funext j
  by_cases neg : j≤0
  · rw [write,if_neg (by omega),packed,packed,if_pos neg,if_pos neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [write,Decade.east,Decade.east,Nat.testBit_xor]
  by_cases s : i=7
  · subst i
    rw [if_pos (by decide),show (128:Nat).testBit 7=true by decide]
    change (!x.testBit 7)=(x.testBit 7 ^^ true)
    simp
  have f : (128:Nat).testBit i=false := Nat.testBit_two_pow_of_ne (n:=7) (by omega)
  rw [if_neg (by omega),f,Bool.xor_false]

set_option maxRecDepth 4000 in
private theorem switchA : Spin (states true 1) (states false 1)
    0x3466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 :=
  by decide +kernel

private def first : Box :=
  ⟨16,0xfc6af46aec6ad46acc6abc6ab46a946a8c6a7c6a6c6a546a3c6a346a146a0c6a⟩
private def second : Box :=
  ⟨14,0xf6abd6abc6abb6aba6ab96ab86ab76ab56ab46ab36ab26ab16ab06ab⟩

private theorem switchB : Spin (states false 13) first 0x1e3868c16284880e182840608080 :=
  by decide +kernel

private theorem passA : Pass (cmd (11+13)) first second
    0x8104082850c18387102068d1830007042428c1610605140c401 := by decide +kernel

private theorem passB : Pass (cmd (11+14)) second (states false 0)
    0xe1ce1c48919b38306a548f1c3b339252519272baa7c49804 := by decide +kernel

private theorem mutedB : ∀ i : Fin second.size, second.get i.val%256=171 := by
  decide +kernel

variable {v : Bool} {u : Row}

theorem early_switch (h : Node true u) : Crossing (write u true) 12 false := by
  have a : Phase false 1 (write u true) := by
    rw [show true=(!u 8) by rw [(marked h).2];rfl]
    obtain ⟨x,g,rfl⟩ := h
    exact ⟨_,invert g switchA,flip _ _⟩
  refine ⟨forward a 12 (by decide),?_⟩
  intro t _ l e
  have p := (position (forward a t (by omega)) (by omega)).1.mp e
  unfold moment at p
  simp only [Bool.false_eq_true,↓reduceIte] at p
  omega

theorem late_switch (h : Node false u) : Crossing (write u false) 15 false := by
  have a : ∃ x, InBox x first ∧ write u false=packed (ground (11+13)) x := by
    rw [show false=(!u 8) by rw [(marked h).2];rfl]
    obtain ⟨x,g,rfl⟩ := h
    exact ⟨_,invert g switchB,flip _ _⟩
  obtain ⟨x,p,m⟩ := a
  have b := Lifetime.advance p passA
  have c := Lifetime.advance b.2 passB
  let y := Watched.tick (cmd (11+13)).1 x
  have e : run (write u false) 1=packed (ground (11+14)) y := by
    rw [m,run,run,Lifetime.step _ b.1]
  have t : Stored false (run (write u false) 2) := by
    refine ⟨_,c.2,?_⟩
    rw [run,e,Lifetime.step _ c.1]
    rfl
  apply append (n:=2) rfl t
  intro j l q
  rw [show j=1 by omega,e,cue]
  obtain ⟨i,g⟩ := b.2
  have z : y%256=171 := by
    rw [←show y%65536%256=y%256 by omega,g]
    exact mutedB i
  omega

def delay (v b : Bool) :=
  if v then (if b then 12 else 27) else (if b then 3 else 15)
def target (v b : Bool) := (!v) && b

theorem dispatch (h : Node v u) (b : Bool) :
    Crossing (write u b) (delay v b) (target v b) := by
  have e : write u (!v)=u := by rw [←(marked h).2,unchanged]
  cases v <;> cases b
  · exact late_switch h
  · rw [show write u true=u from e]
    exact ordinary h
  · rw [show write u false=u from e]
    exact ordinary h
  exact early_switch h

end Rule30.Quick.Seven.Life
