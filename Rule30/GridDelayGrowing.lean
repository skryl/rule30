import Rule30.GridDelaySection

/-!
The same finite input repeatedly presents the arithmetic result and
any prescribed finite prefix of output taps. At these very instants,
an unbounded continuation runs on deeper rays. Every finite assignment
recurs and the first selected bit acts on the adjacent ray in one tick.
The intervals in GridDelaySection are the generated words of this orbit.
-/
namespace Rule30.Grid.DelayWord.Return
open Supply (row time)
open Ruler (frame)
open Increment (Digit Holds)

theorem xor_now (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit)
    (i m : Nat) :
    let y := row x u v k a
    let p := period u v k n
    let j := address y p i
    let t := time x u v k+9+p*2^i*m
    frame y (t+1) (j-1)=(frame y t (j-1) ^^ frame y t j) := by
  let y := row x u v k a
  let p := period u v k n
  let j := address y p i
  let t := time x u v k+9+p*2^i*m
  have b : frame y t (j+1)=false :=
    ((taps x u v e k n a).right i (time x u v k+9) m
      (j:=j+1) (by change j<j+1;omega)).trans
      (virgin x u v e k n a i _ (by omega))
  change frame y (t+1) (j-1)=(frame y t (j-1) ^^ frame y t j)
  rw [HiddenTile.advance,show j-1+1=j by omega,show j-1+2=j+1 by omega,b,
    localRule,Bool.or_false]

/-- One fixed initial word works for every depth and every later
assignment. The first n taps display the fixed output. Only the
subsequence of returns depends on the additional assignment. -/
theorem growing (u v : Word) (k n : Nat) (a b : Digit) (w : Nat → Bool)
    (l : u.length=n+2) :
    ∃ x : Word,x.length=u.length ∧
      let y := row x u v k a
      let p := period u v k n
      let r := address y p
      let t := time x u v k+9
      ∀ i d (z : Nat → Bool),∃ m<2^(d+1),∀ j,
        let s := t+p*2^i*(m+2^(d+1)*j)
        Holds (frame y s) 0 b ∧
        (∀ h<n,frame y s (Reservoir.tap a h)=w h) ∧
        (∀ h≤d,frame y s (r (i+h))=z h) ∧
        frame y (s+1) (r i-1)=(frame y s (r i-1) ^^ z 0) := by
  obtain ⟨x,e,g,f⟩ := Supply.complete u v k n a b w l
  refine ⟨x,e,?_⟩
  dsimp only
  intro i d z
  let y := row x u v k a
  let p := period u v k n
  let r := address y p
  let t := time x u v k+9
  have h := taps x u v e k n a
  obtain ⟨m,q,M⟩ := Ladder.exhaustive h i t (d+1) z
  refine ⟨m,q,?_⟩
  intro j
  let c := m+2^(d+1)*j
  let s := t+p*2^i*c
  have g0 (v0 : Int) (a0 : -↑(depth u v k n)≤v0) : frame y s v0=frame y t v0 := by
    have z0 : r i< -↑(depth u v k n)-↑i := (far x u v e k n a i).2
    exact h.right i t c (by change r i<v0;omega)
  have b0 : frame y s (r i)=z 0 := M j 0 (by omega)
  refine ⟨?_,?_,fun j0 l0 => M j j0 (by omega),?_⟩
  · intro h0 l0
    exact (g0 _ (by unfold depth;omega)).trans (g _ l0)
  · intro h0 l0
    exact (g0 _ (low u v k n a h0 l0)).trans (f _ l0)
  exact (xor_now x u v e k n a i c).trans (congrArg (fun z0 => frame y s (r i-1) ^^ z0) b0)

/-- The physical interval above a chosen target returns after 2^d
epochs. Translation is at one site per tick. -/
theorem reuse (x u v : Word) (e : x.length=u.length) (k n : Nat) (a : Digit)
    (i d m : Nat) :
    let y := row x u v k a
    let p := period u v k n
    let r := address y p
    let t := time x u v k+9
    let z := Ladder.phase y p i t m
    Rightmost (frame z (Ladder.delay p i*2^d)) z (r (i+d)) := by
  have h := taps x u v e k n a
  let t := time x u v k+9
  let y := row x u v k a
  let p := period u v k n
  let r := address y p
  have q := Ladder.reusable h i t d (Ladder.lines y p r i t m)
    (Ladder.phase y p i t m) (Ladder.stable h i t m)
  rw [Ladder.unedited h i t d m] at q
  exact q

end Rule30.Grid.DelayWord.Return
