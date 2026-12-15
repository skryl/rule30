import Rule30.CompassQueueFlareGroveWritten

/-! The physical installation exposes each input in a single
cell. Changing a flag cannot change any other cell, including the
long parts of the row between trials. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}
open Cut.Double (stretch)
open Bell.Crest.Scan.Relay (anchor atSlot copied patternAt)

def pin (d i : Nat) : Int := anchor (2*(base d+i)) + if i=0 then 12 else 13
def spread (d : Nat) (w : Word) := stretch (pack d w)

theorem double (h : w.length=2^d) :
    size (spread d w)=2*base d := by
  rw [spread,pack,Cut.Double.stretched,scale,Cut.Double.length]
  have a := count h
  omega

theorem address (h : w.length=2^d) :
    code.row (input d w)=Bell.Crest.Scan.Relay.board (spread d w) := by
  rw [installed h,Cut.Double.identity,Bell.Crest.Scan.Relay.encoded,spread]

theorem symbol (d : Nat) (w : Word) (i : Nat) :
    let p := Bell.Crest.Scan.Relay.data (spread d w) i
    (p.1 || !p.2)=true ↔ i%2=0 ∧ w[i/2]?=some true := by
  rw [spread,pack,Cut.Double.stretched]
  exact (copied _ _ _ i).trans
    ((Cut.Double.fault _ _ _ i).trans (and_congr_right fun _ => bit d w _))

private theorem defaults (z : Word) (k : Nat) :
    (k=0 → (Bell.Crest.Scan.Relay.data z k).2=true) ∧
    (k≠0 → (Bell.Crest.Scan.Relay.data z k).1=false) := by
  simp only [Bell.Crest.Scan.Relay.data]
  split <;> simp_all

theorem literalPin (h : w.length=2^d) (l : i<w.length) :
    code.row (input d w) (pin d i)=if i=0 then w[i] else !w[i] := by
  have a := enough d
  have g := atSlot (spread d w) (2*i) (by rw [double h];omega)
  rw [double h,show 2*base d+2*i=2*(base d+i) by omega] at g
  have b := symbol d w (2*i)
  dsimp only at b
  rw [and_iff_right (show 2*i%2=0 by omega),show 2*i/2=i by omega,
    List.getElem?_eq_getElem l,Option.some.injEq] at b
  have r := defaults (spread d w) (2*i)
  rw [address h,pin]
  split
  · rename_i p
    rw [g.1]
    rw [r.1 (by omega),Bool.not_true,Bool.or_false] at b
    exact (show ∀ x y : Bool, (x=true ↔ y=true) → x=y by decide) _ _ b
  rename_i p
  rw [g.2]
  rw [r.2 (by omega),Bool.false_or] at b
  exact (show ∀ x y : Bool, ((!x)=true ↔ y=true) → x=(!y) by decide) _ _ b

private def pairAt (d : Nat) (w : Word) (j : Nat) :=
  Bell.Crest.Scan.Relay.data (spread d w) j

private theorem matching (d : Nat) (w v : Word) (k : Nat)
    (l : k%2≠0 ∨ w[k/2]?=v[k/2]?) :
    pairAt d w k=pairAt d v k := by
  have equal : ∀ (p q : Bool × Bool),
      (k=0 → p.2=true) ∧ (k≠0 → p.1=false) →
      (k=0 → q.2=true) ∧ (k≠0 → q.1=false) →
      ((p.1 || !p.2)=true ↔ (q.1 || !q.2)=true) → p=q := by
    intro p q a b e
    by_cases u : k=0
    · have x := a.1 u
      have y := b.1 u
      rw [x,y,Bool.not_true,Bool.or_false,Bool.or_false] at e
      exact Prod.ext ((show ∀ x y : Bool, (x=true ↔ y=true) → x=y by decide) _ _ e)
        (x.trans y.symm)
    have x := a.2 u
    have y := b.2 u
    rw [x,y,Bool.false_or,Bool.false_or] at e
    exact Prod.ext (x.trans y.symm)
      ((show ∀ x y : Bool, ((!x)=true ↔ (!y)=true) → x=y by decide) _ _ e)
  apply equal _ _ (defaults _ _) (defaults _ _)
  exact (symbol d w k).trans ((and_congr_right fun g => by
    rw [l.resolve_left (fun f => f g)]).trans (symbol d v k).symm)

theorem onlyPin (h : w.length=2^d) (g : v.length=2^d)
    (s : ∀ k, k≠i → w[k]?=v[k]?) (x : Int) (a : x≠pin d i) :
    code.row (input d w) x=code.row (input d v) x := by
  rw [address h,address g,Bell.Crest.Scan.Relay.board,Bell.Crest.Scan.Relay.board,
      double h,double g]
  split
  · rw [patternAt,patternAt,double h,double g]
    let k := (x-anchor (2*base d)).toNat/143
    change Bell.Crest.Scan.Relay.field (pairAt d w k).1 (pairAt d w k).2
        (x-anchor (2*base d+k)) =
      Bell.Crest.Scan.Relay.field (pairAt d v k).1 (pairAt d v k).2
        (x-anchor (2*base d+k))
    by_cases l : k=2*i
    · rw [l,show 2*base d+2*i=2*(base d+i) by omega]
      have u := defaults (spread d w) (2*i)
      have z := defaults (spread d v) (2*i)
      unfold pin at a
      unfold pairAt
      by_cases p : i=0
      · rw [if_pos p] at a
        rw [Bell.Crest.Scan.Relay.field,Bell.Crest.Scan.Relay.field,
          if_neg (show x-anchor (2*(base d+i))≠12 by omega),
          if_neg (show x-anchor (2*(base d+i))≠12 by omega),u.1 (by omega),z.1 (by omega)]

      rw [if_neg p] at a
      have e : x-anchor (2*(base d+i))≠13 := by omega
      rw [u.2 (by omega),z.2 (by omega)]
      simp only [Bell.Crest.Scan.Relay.field,e,↓reduceIte]
    have u : k%2≠0 ∨ w[k/2]?=v[k/2]? := by
      by_cases p : k%2=0
      · exact .inr (s _ (by omega))
      exact .inl p
    rw [matching d w v k u]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
