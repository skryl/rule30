import Rule30.OnePhysical

/-!
An implementation of the second pass with two pending bits.
The reader never stores either row. Actions are selected from the
fixed table before each pass. The only numeric register is Meter.
-/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open Plan (Target)

def delayed (r : Rate) (f : Meter → Meter) (q b c : Bool) (w : Word) (z : Meter) : Meter :=
  match w with
  | y::u::v::ys =>
    let a := y ^^ (b || c)
    delayed r f (q && !a) a b (u::v::ys) (repeatOp f (r.units q) z)
  | _ => z

theorem delayed_eq (r : Rate) (f : Meter → Meter) (q b c : Bool) (w : Word) (z : Meter) :
    delayed r f q b c w z=scan r f q (inverse b c w.dropLast.dropLast) z := by
  induction w generalizing q b c z with
  | nil => rfl
  | cons y w ih =>
    match w with
    | [] => rfl
    | [_] => rfl
    | u::v::ys =>
      rw [delayed]
      exact ih _ _ _ _

def fillGap (skip : Bool) (d : Nat) (x y : Line) : Meter :=
  let a := scan .lead (take 0) true x.contents (.up d)
  if a.spilled && skip then a
  else
    let b := delayed .lead (give 1) true x.near x.far y.contents (.up a.amount)
    if a.spilled then .down b.amount else b

def fillWidth (r k d : Nat) (x y : Line) : Meter :=
  let a := scan (.all k) (take r) true x.contents (.up d)
  if a.spilled then .down (delayed (.all k) (give r) true x.near x.far y.contents a).amount
  else delayed (.all k) (give 1) true x.near x.far y.contents a

def consume {p : Target} (f : Bool) (x y : Line) (s : State p) : State p :=
  match s.mode with
  | .read a b i =>
    if f then
      let r := inc i
      upon a b r (fillGap (skip (record a b r)) s.count x y)
    else s
  | .grow a => result a (fillWidth (radix p) (2*body a.prod) s.count x y)
  | .wait a => arrive a (if f then fillGap false s.count x y else .up s.count)
  | _ => s

theorem consume_eq {p : Target} (f : Bool) (x y : Line) (s : State p) :
    consume f x y s=listen f x y s := by
  obtain ⟨m,d⟩ := s
  cases m <;> simp only [consume,listen,serial,fillGap,fillWidth,readGap,readWidth,delayed_eq]

end Rule30.One
