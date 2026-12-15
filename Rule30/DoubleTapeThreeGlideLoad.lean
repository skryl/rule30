import Rule30.DoubleTapeThreeGlide

/-!
The extended trit command needs 404 + 909n lower cells and leaves
any prescribed next tape available. Its displacement is 101n east
over 404 + 1010n ticks, independently of its trit and key.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Glide
open Ruler Receiver.Wave.Dispatch Routing.Op
open Two.Feedback.Five
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def stockCode (n : Nat) :=
  pack (fun i => stock 0 (-↑(span n)+i-406)) (2*drift n)

def extra (n : Nat) (y : Row) :=
  Loop.load (stockCode n) (drift n) (span n) (shift (base y) (-404))

def make (n : Nat) (k : Key) (y : Row) : Row := fun i =>
  if i< -404 then extra n y (i+404) else card k (i-2)

variable {x y : Row} {q : State} {k : Key} {n b t : Nat}

theorem space (n : Nat) : span n≤2*drift n := by unfold span drift;omega

theorem make.pins (n : Nat) (k : Key) (a : Pins x b y) :
    Pins (make n k x) (404+span n+b) (make n k y) := by
  have f : Pins (shift (base x) (-404)) b (shift (base y) (-404)) := by
    intro i lo hi
    exact Loop.load.pins _ _ _ (by decide : 404≤2*404) a (i+ -404) (by omega) (by omega)
  intro i lo hi
  rw [make,make]
  split
  · exact Loop.load.pins _ _ _ (space n) f (i+404) (by omega) (by omega)
  rfl

theorem drive (l : Down x (make n k y)) : Drive x k := by
  intro i lo hi
  have e := l (i+2) (by omega)
  rwa [shift,show i+2+ -2=i by omega,make,if_neg (by omega),show i+2-2=i by omega] at e

theorem initial (l : Down x (make n k y)) (i : Int) (hi : i<0) :
    shift x (-406) i=extra n y i := by
  have e := l (i-404) (by omega)
  rwa [shift,show i-404+ -2=i+ -406 by omega,make,if_pos (by omega),
    show i-404+404=i by omega] at e

theorem full (n : Nat) (y : Row) :
    Fits (extra n y) (-↑(span n)) (2*drift n) (stockCode n) ∧
    LeftEq (Guarded.after (extra n y) (drift n) (span n)) (shift (base y) (-404)) := by
  have f : Fits (extra n y) (-↑(span n)) (2*drift n) (stockCode n) := by
    intro j hj
    have a := Loop.load.start (v:=stockCode n) (t:=drift n) (w:=2*drift n)
      (y:=shift (base y) (-404)) (x:=Loop.load (stockCode n) (drift n) (2*drift n)
        (shift (base y) (-404))) (fun _ _ => rfl) (Nat.le_refl _) j hj
    rw [Loop.load,shift] at a
    rw [extra,Loop.load,shift]
    rwa [show -↑(2*drift n:Nat)+↑j+(↑(2*drift n:Nat)-2*↑(drift n))=
      -↑(span n)+↑j+(↑(span n)-2*↑(drift n)) by omega] at a
  exact ⟨f,Loop.load.endTape (v:=stockCode n) (t:=drift n)
    (w:=span n) (y:=shift (base y) (-404)) (fun _ _ => rfl) f⟩

theorem stocked (l : Down x (make n k y)) : Stocked x n := by
  intro i lo hi
  have e := initial l (i+406) (by omega)
  rw [shift,show i+406+ -406=i by omega] at e
  rw [e]
  have v := (full n y).1 (i+406+↑(span n)).toNat (by have := space n;omega)
  rwa [stockCode,pack_bit,decide_eq_true (by have := space n;omega),Bool.true_and,
    show -↑(span n)+↑(i+406+↑(span n)).toNat=i+406 by omega,
    show i+406-406=i by omega] at v

private theorem edge (n : Nat) (y : Row) (lt : t<drift n) (i : Int)
    (lo : -↑(span n)≤i) (hi : i< -↑(span n)+2) :
    frame (extra n y) t i=stock t (i-406) := by
  have e : frame (extra n y) t i=frame (shift (stock 0) (-406)) t i := by
    apply light_cone
    intro j a b
    have v := (full n y).1 (j+↑(span n)).toNat (by omega)
    rw [stockCode,pack_bit,decide_eq_true (by omega),Bool.true_and,
      show -↑(span n)+↑(j+↑(span n)).toNat=j by omega] at v
    exact v
  rw [e,move,shift,phase,Nat.zero_add]
  rfl

private theorem lower (l : Down x (make n k y)) (a : Arrival x q) :
    ∀ u≤drift n, ∀ i< -↑(span n), frame (shift x (-406)) u i=frame (extra n y) u i := by
  intro u
  induction u with
  | zero => intro _ i hi;rw [Ruler.origin,Ruler.origin,initial l i (by omega)]
  | succ u ih =>
    intro le i hi
    have more (j : Int) (hj : j< -↑(span n)+2) :
        frame (shift x (-406)) u j=frame (extra n y) u j := by
      by_cases lo : j< -↑(span n)
      · exact ih (by omega) j lo
      rw [edge n y (by omega) _ (by omega) hj,move,shift,(stocked l).shared _ _ (by omega),
        clean a n _ (by omega) _ (by omega),Nat.zero_add]
      rfl
    rw [Ruler.add,Ruler.add,tick,tick,more _ (by omega),more _ (by omega),more _ (by omega)]

theorem launch (l : Down x (make n k y)) (h : Mode x q) :
    Down (run (moveBy x n) 404) y ∧ Mode (run (moveBy x n) 404) (next k q) := by
  have a := (drive l).arrive h
  have r := arrive a (stocked l)
  refine ⟨r.lower ?_,r.next⟩
  intro i hi
  have v := (full n y).2 (i+404) (by omega)
  rw [Guarded.after,shift,←lower l a _ (Nat.le_refl _) _ (by omega),move,shift,shift,
    show i+404+ -404=i by omega,show i+404+ -↑(span n)+ -406=i+ -2+ -↑(span n) by omega] at v
  exact v

theorem send (l : Down x (make n k y)) (h : Mode x q) :
    let z := Guarded.after x (404+drift n) (404+span n)
    Down z y ∧ Mode z (next k q) := by
  have v := launch l h
  rw [Cards.run_after,moveBy,Guarded.after_after,Nat.add_comm (drift n),Nat.add_comm (span n)] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Glide
