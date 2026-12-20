import Rule30.TrackSpoolDuoPathMarkTape
import Rule30.TrackSpoolDuoPathFeedback

/-! Remove any single surviving marker in the first bank. Its
physical consumer inverts the second decision. The next readout
is the entire corresponding raw tape with a changed broadcast
and one injected parity flip immediately after the chosen slot.
Such a tape need not itself encode two equal legal banks. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 230000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def answer (l : Twin.Bank) (a : Twin.Token) (r v : Twin.Bank) :=
  let g := tested p s
  let b := tested p (Two.step p s)
  let q := s.pc
  changed (gateAt p q g) (mask₂ p q g (!b)) (Hit.left q l)
    (symbolAt q l a) (remaining q r ++ Hit.tail q v)

def location (u v : Twin.Bank) (j : Nat) :=
  (Hit.header p s.pc (tested p s) (symbols s.pc u v)).length +
    index (Twin.symbols n) (radius p s.pc) j

variable {p s} {x : Row} {z : Int} {l r v : Twin.Bank} {a : Twin.Token}

theorem branch (d : Ready p s.pc x z (symbols s.pc (l++a::r) v))
    (f : Twin.Fit s (l++a::r)) (e : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s))
    (b : kept (gateAt p s.pc (tested p s)) zero (Hit.left s.pc l) (symbolAt s.pc l a)=true) :
    let u := l++a::r
    let w := symbols s.pc u v
    let y := Hit.trial p s.pc (tested p s) w x z
      (index (Twin.symbols n) (radius p s.pc) l.length)
    Hit.decision p s.pc z w.length u.length y=Pair.changed (Pair.pairValue p s) := by
  let A := Twin.symbols n
  let R := radius p s.pc
  let g := gateAt p s.pc (tested p s)
  let t := symbolAt s.pc l a
  have y := passes A R g zero (Hit.left s.pc l) t (remaining s.pc r) b
  have m := shortIndex A R g (Hit.left s.pc l) t (remaining s.pc r)
  dsimp only [t] at m y
  rw [←split,Hit.sizeLeft] at m y
  exact Hit.edited d f e h y m

theorem result (d : Ready p s.pc x z (symbols s.pc (l++a::r) v))
    (f : Twin.Fit s (l++a::r)) (e : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s))
    (lit : sample p s.pc (tested p s) x z (symbols s.pc (l++a::r) v).length l.length=true) :
    let u := l++a::r
    let w := symbols s.pc u v
    let m := w.length
    let k := location p s u v l.length
    let j := date p s.pc m 1+1
    let t := date p s.pc m 2
    let y := Hit.replay p s.pc x z m k
    run x j (z-↑k+↑j)=true ∧
    (∀i,Quad.Cut.edit x j z k i≠run x j i ↔ i=z-↑k+↑j) ∧
    Hit.decision p s.pc z m u.length (run x t)=Pair.pairValue p s ∧
    Hit.decision p s.pc z m u.length y=Pair.changed (Pair.pairValue p s) ∧
    screen p s.pc z m u.length 2 t y (Rule30.step y)=answer p s l a r v := by
  have b := lit
  rw [taken _ d e,←counts p s.pc (tested p s) e] at b
  have c := branch d f e h b
  have d' := d
  rw [splitAll] at d'
  have y := whole _ _ _ d' b (fits₂ p s.pc (tested p s) (!tested p (Two.step p s)))
  dsimp only at y
  rw [←splitAll,Hit.sizeLeft] at y
  dsimp only [location]
  rw [Hit.timing]
  refine ⟨?_,Hit.support _ _ _ _,Hit.original d f e h,c,?_⟩
  · dsimp only [sample] at lit
    rw [Hit.anchor p s.pc (tested p s) (symbols s.pc (l++a::r) v)] at lit
    rw [Int.natCast_add,←Int.sub_sub]
    exact lit
  dsimp only [Hit.decision] at c
  simp only [screen,c,Pair.changed,Pair.pairValue,show ¬(2:Nat)=0 by decide,
    show ¬(2:Nat)=1 by decide,↓reduceIte]
  exact y

end Rule30.TrackSpool.Duo.Twins.Path.Mark
