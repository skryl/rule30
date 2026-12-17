import Rule30.BobbinWheelRead

/-! Absolute source dates for every successive sweep. The schedule
is endogenous. After an input replacement the edited tape has its
own sweep lengths, which the same formula recovers. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def date (j n d : Nat) (v : Page) : Nat → Nat
  | 0 => j
  | k+1 => date j n d v k+(page (n+k) d (rotate v k)).length

def track (x : Word) (j n d : Nat) (v : Page) :=
  ∀k,let w := rotate v k
     let t := date j n d v k
     phase t=4 ∧ line source x t=page (n+k) d w ∧
       Tally.writes x t (positions w) (digits w)

variable {v : Page} {d n j : Nat} {a x : Word}

theorem reading (n d : Nat) (v : Page) :
    marked (page n d v) (positions v) (digits v) := Tally.wider (Tally.wider (known v) _) _

theorem continues (e : phase j=4) (q : line source x j=page n d v) : track x j n d v := by
  intro k
  induction k with
  | zero => exact ⟨e,q,Tally.writePage e q (reading _ _ _) (distinct _ _)⟩
  | succ k ih =>
    have g := advance ih.1 ih.2.1 (progress _ _ _).2
    exact ⟨g.1,g.2,Tally.writePage g.1 g.2 (reading _ _ _) (distinct _ _)⟩

theorem revise (l : a.length=v.length) (n d : Nat) :
    Maps (patch (page n d v) (positions v) a) (page (n+1) d (update v a)) := by
  rw [page,bank,Tally.before (Tally.wider (known _) _),Tally.before (known _)]
  exact Weft.joined (Weft.joined (change l) (Trit.transfer _ _)) (Trit.transfer _ _)

theorem resume (e : phase j=4) (l : a.length=v.length)
    (q : line source x j=patch (page n d v) (positions v) a) :
    let k := j+(page n d v).length
    Tally.writes x j (positions v) a ∧ track x k (n+1) d (update v a) := by
  have g := advance e q (revise l n d)
  rw [Tally.same] at g
  have p := Tally.changed (distinct _ _) (reading n d v) (l.trans (all v).symm)
  exact ⟨Tally.writePage e q p (distinct _ _),continues g.1 g.2⟩

def alternative (x : Word) (j n d : Nat) (v : Page) :=
  ∀a : Word,a.length=v.length →
    let u := line source x j
    let z := patch u (positions v) a
    let k := j+u.length
    (∃y,line source y j=z) ∧
    ∀y,line source y j=z →
      Tally.writes y j (positions v) a ∧ track y k (n+1) d (update v a) ∧
      (total a≤d → second y k (n+1) d v.length (total a) (update v a))

theorem changes (e : phase j=4) (b : Alphabet.count v≤d) (h : 2*d≤n/3)
    (q : line source x j=page n d v) : alternative x j n d v := by
  intro a l
  dsimp only
  rw [q]
  refine ⟨⟨_,(Fifo.Spool.restart _ _ 0).1⟩,?_⟩
  intro y z
  obtain ⟨p,w⟩ := resume e l z
  refine ⟨p,w,?_⟩
  intro m
  obtain ⟨s,_,_,g⟩ := transfer l
  rw [count] at b
  exact computes (w 0).1 g m (by omega) (by omega) (w 0).2.1

theorem ordinary (e : phase j=4) (b : Alphabet.count v≤d) (h : 2*d≤n/3)
    (q : line source x j=page n d v) :
    let k := j+(page n d v).length
    Tally.writes x j (positions v) (digits v) ∧
    second x k (n+1) d v.length (mass v) (shift v) ∧ alternative x j n d v := by
  have g := advance e q (progress v n d).2
  refine ⟨Tally.writePage e q (reading n d v) (distinct _ _),?_,changes e b h q⟩
  have l := (regular v).1
  rw [count] at b
  exact computes g.1 (regular v).2.2.2 (by omega) (by omega) (by omega) g.2


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
