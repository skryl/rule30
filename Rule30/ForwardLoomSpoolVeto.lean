import Rule30.ForwardLoomSpoolTerminal

/-! One cell controls the oscillator and the genuine empty parse.
Low gates have a real singleton at an unaligned address. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → invert
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (tap)

def edit (n : Nat) (w : Word) := invert (release n w) (pin n w)
def altered (n : Nat) (w : Word) : Row := fun r => edit n w (r+↑(ticks n w))

variable {n b c z : Nat} {s w : Word}

theorem single (n : Nat) (w : Word) (r : Int) :
    edit n w r≠release n w r ↔ r=pin n w := by
  rw [edit,invert];split <;> simp_all

theorem Past.rightmost (p : Past n w) :
    let q := clock n w
    Rightmost (altered n w) (q.row (age n w)) (tap q (Fold.index n)) := by
  let q := clock n w
  have g (r : Int) : q.row (age n w) r=release n w (r+↑(ticks n w)) := by
    rw [Clock.row,Ruler.frame,show q.P=Fold.period n from pace n w,release,p.installed,wrapped]
    rfl
  have u : tap q (Fold.index n)+↑(ticks n w)=pin n w := p.position
  refine ⟨?_,?_⟩
  · rw [altered,g,u];exact (single n w _).mpr rfl
  intro r d
  rw [altered,g]
  apply Classical.byContradiction
  intro t
  have a := (single n w _).mp t
  change tap q (Fold.index n)<r at d
  omega

theorem erased (h : Valid n b z s) (l : c≤n) (a : b≤c) (k : Nat) :
    let v := input n b c z s
    (clock n v).parse (altered n v) k []=false := by
  let v := input n b c z s
  let q := clock n v
  have p := h.past l
  have m := p.rightmost
  have e : q.E+age n v=launch (3*Fold.index n) [] := by
    change launch (address n v) v+_=_
    rw [←launchDate h l a,p.finish,Rotor.Front.Pair.Compass.Queue.vacant];rfl
  apply Bool.eq_false_iff.mpr
  intro d
  have u := Glass.address e d (fun r f =>
    m.2 _ (Int.lt_trans (q.decrease (3*Fold.index n+1)) f))
  subst k
  have g := p.light (Nat.le_refl _)
  exact m.1 ((g _ _ d).trans (g.fired e).symm)

theorem ghost (h : Valid n b z s) (a : c<b) :
    let v := input n b c z s
    let q := clock n v
    q.parse (q.row (age n v)) (Fold.order n (b-c)) [true]=true := by
  have l : c≤n := by have := h.le;omega
  have p := h.past l
  dsimp only
  rw [p.identical,rowAt,p.equalTime,h.expand l]
  exact Fold.ghost n h.previous a

theorem unaligned (h : Valid n b z s) (a : c<b) (d : Nat) (v : Word) :
    let u := input n b c z s
    let q := clock n u
    q.parse (q.row (age n u)) (3*d) v=false := by
  apply Bool.eq_false_iff.mpr
  intro l
  have e := (Spark.Source.unique (ghost h a) l).1
  unfold Fold.order at e;omega

end Rule30.ForwardLoom.Spool
