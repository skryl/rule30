import Rule30.CompassGrowthCounterRacePairTagShiftColumnNineDirect

/-!
Any finite binary message can be loaded at a stationary port.
The cells to its east start blank. At the appropriate delay a
second stationary port sees the entire message in order. The
second copy is transmitted by the orbit, with no second payload
in the input. Each arrival is sensitive to a single cell on each
intermediate turn of the rightmost characteristic.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Payload
open Ruler (frame)

abbrev Stream := Nat → Bool

def clear (z : Row) (X : Int) := ∀q>X,z q=false
def repeats (z : Row) (X : Int) (L D : Nat) :=
  ∀q>X-↑L,frame z D q=z q

variable {z : Row} {X : Int} {L D t j m : Nat} {f : Stream}

theorem outside (a : clear z X) (t : Nat) : clear (run z t) (X+↑t) := by
  intro q l
  induction t generalizing q with
  | zero => rw [run];exact a _ (by omega)
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

theorem twice (a : repeats z X L D) : repeats z X (L+1) (D+D) := by
  intro q l
  rw [Ruler.add]
  by_cases b : frame z D q=z q
  · have e : ∀j≥q,frame z D j=z j := by
      intro i h
      by_cases g : i=q
      · rw [g,b]
      exact a _ (by omega)
    exact (Ruler.same e D q (Int.le_refl _)).trans b
  have g : Rightmost (frame z D) z q := ⟨b,fun _ h => a _ (by omega)⟩
  exact (by decide : ∀a b c : Bool,a≠b → b≠c → a=c) _ _ _ (Ruler.front g D).1 b

theorem universal (a : clear z X) (L : Nat) : repeats z X L (2^L) := by
  induction L with
  | zero =>
    intro q h
    rw [frame,outside a _ _ (by omega),a _ (by omega)]
  | succ L ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact twice ih

theorem multiple (a : repeats z X L D) (m : Nat) : repeats z X L (D*m) := by
  induction m with
  | zero => rw [Nat.mul_zero];intro q _;rw [Ruler.origin]
  | succ m ih =>
    rw [Nat.mul_succ]
    intro q l
    rw [Ruler.add]
    exact (Ruler.same (a:=q) (fun _ h => ih _ (by omega)) D _ (Int.le_refl _)).trans (a q l)

theorem power (a : clear z X) (b : 2^L ∣ D) : repeats z X L D := by
  obtain ⟨m,rfl⟩ := b
  exact multiple (universal a L) m

theorem arrive (a : repeats z X L D) (l : t<L) :
    run z (D+t) (X+↑D)=run z t X := by
  have e := Ruler.same (a:=X-↑t) (x:=frame z D) (y:=z)
    (fun _ h => a _ (by omega)) t _ (Int.le_refl _)
  rw [←Ruler.add,frame,frame,show X-↑t+↑(D+t:Nat)=X+↑D by omega,
    show X-↑t+↑t=X by omega] at e
  exact e

def flip (z : Row) (q : Int) := Growth.replace z q (!z q)

theorem difference (z : Row) (q : Int) : Rightmost (flip z q) z q := by
  constructor
  · rw [flip,Growth.replace,if_pos rfl];simp
  intro r h
  rw [flip,Growth.replace,if_neg (by omega)]

def load (z : Row) (X : Int) (f : Stream) : Nat → Row
  | 0 => z
  | t+1 =>
    let y := load z X f t
    if run y t X=f t then y else flip y (X-↑t)

theorem region (z : Row) (X : Int) (f : Stream) (L : Nat) (q : Int)
    (l : q≤X-↑L ∨ X<q) : load z X f L q=z q := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [load]
    split
    · exact ih (by omega)
    rw [flip,Growth.replace,if_neg (by omega)]
    exact ih (by omega)

theorem loaded (z : Row) (X : Int) (f : Stream) (l : t<L) :
    run (load z X f L) t X=f t := by
  induction L with
  | zero => omega
  | succ L ih =>
    let y := load z X f L
    rw [load]
    split
    · rename_i e
      by_cases b : t=L
      · rw [b,e]
      exact ih (by omega)
    rename_i e
    by_cases b : t=L
    · subst t
      have g := ((difference y (X-↑L)).after L).1
      rw [show X-↑L+↑L=X by omega] at g
      exact (by decide : ∀a b c : Bool,a≠b → b≠c → a=c) _ _ _ g e
    rw [((difference y (X-↑L)).after t).2 X (by omega)]
    exact ih (by omega)

theorem delayed (b : repeats z X L D) (l : t<L) (e : run z t X=f t) :
    run z (D+t) (X+↑D)=f t := (arrive b l).trans e

theorem causal_at (a : run z (D+t) (X+↑D)=run z t X) (h : j≤D) :
    let u := t+j
    let q := X+↑j
    let w := flip (run z u) q
    (∀v<D-j,run w v (X+↑D)=run z (u+v) (X+↑D)) ∧
    run w (D-j) (X+↑D)≠run z t X := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro v b
    rw [run_add z (t+j) v]
    exact ((difference (run z (t+j)) (X+↑j)).after v).2 (X+↑D) (by omega)
  have e := ((difference (run z (t+j)) (X+↑j)).after (D-j)).1
  rw [show X+↑j+↑(D-j:Nat)=X+↑D by omega,←run_add,show t+j+(D-j)=D+t by omega,
    a] at e
  exact e

theorem causal (a : repeats z X L D) (l : t<L) (h : j≤D) :
    let u := t+j
    let q := X+↑j
    let w := flip (run z u) q
    (∀v<D-j,run w v (X+↑D)=run z (u+v) (X+↑D)) ∧
    run w (D-j) (X+↑D)≠run z t X := causal_at (arrive a l) h

end Payload

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
