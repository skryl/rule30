import Rule30.TrackAcreRead

/-! The optional Y1 for group i sits on the west edge of the exact
light cone of command i. Flipping it alone flips the later command,
even if every other cell is retained. No earlier command or incoming
state cell is affected. -/
namespace Rule30.TrackAcre
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (Group useful)
set_option Elab.async false

def issue (i : Nat) := Fold.letter (index i)
def port (n i : Nat) := Fold.address n (index i)
abbrev stop := sensor
def pulse (x : Row) (n i t : Nat) := run x (274+t) (site n i+t)

theorem time (i : Nat) : issue i=274+195*index i ∧ 469≤issue i := by
  have h := gap i
  unfold issue Fold.letter;omega

theorem place (n i : Nat) : port n i=site n i+195*↑(index i) := by
  unfold port site Fold.address;omega

theorem arrives (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    let x := install gs b
    let n := count gs.length
    let i := u.length
    let t := issue i
    let z := port n i
    (run x 275 (site n i+1),run x 279 (site n i+5),run x 283 (stop n i),
      run x t z,run x (t+2) (z+2))=(useful g,useful g,useful g,useful g,useful g) := by
  have q := copies u v g b
  have p := (launch u v g b).read
  simp only [Prod.mk.injEq,read,Int.natCast_zero,Int.add_zero] at q
  rw [TrackRibbon.sample,TrackRibbon.shown] at p
  simp only [Prod.mk.injEq] at p
  have d := p.1
  have e := p.2.2.2.2.2.1
  unfold TrackRibbon.focus at d
  rw [show ∀z : Int,-1- -(z+1)=z by intro;omega] at d
  rw [TrackRibbon.raw,show ∀z : Int,z+1+1=z+2 by intro;omega] at e
  exact congr (congrArg Prod.mk q.1)
    (congr (congrArg Prod.mk q.2.2.2.1) (congr (congrArg Prod.mk q.2.2.2.2.2.2)
      (congr (congrArg Prod.mk d) e)))

theorem path (x : Row) (t : Nat) (z : Int) (d : Nat) :
    let y := Recurrent.toggle (run x t) z
    run y d (z+d)=(!run x (t+d) (z+d)) ∧
    ∀p>z+d,run y d p=run x (t+d) p := by
  let y := Recurrent.toggle (run x t) z
  have f (k : Int) (l : z<k) : y k=run x t k := if_neg (by omega)
  have h := Routing.Op.edge y (run x t) d (z+d) (fun i g => f i (by omega))
  rw [Int.add_sub_cancel,show y z=(!run x t z) from if_pos rfl] at h
  dsimp only
  rw [run_add]
  constructor
  · exact (show ∀a b c : Bool,(a ^^ b)=((!c) ^^ c) → a=(!b) by decide) _ _ _ h
  intro p l
  exact light_cone (fun i a _ => f i (by omega))

def changed (x : Row) (n i d : Nat) := Recurrent.toggle (run x (274+d)) (site n i+d)

theorem control (u v : List Group) (g : Group) (b : Bool) (r : Nat) (h : r≤9) :
    let gs := u++g::v
    let x := install gs b
    let n := count gs.length
    let i := u.length
    let t := issue i
    let z := port n i
    let y := changed x n i r
    run y (t-(274+r)) z=(!useful g) ∧
    run y (t+2-(274+r)) (z+2)=(!useful g) ∧
    (∀j>z,run y (t-(274+r)) j=run x t j) := by
  let n := count (u++g::v).length
  let x := install (u++g::v) b
  let i := u.length
  have a := time i
  have w (s : Nat) := path x (274+r) (site n i+r) (issue i+s-(274+r))
  have k (s : Nat) :
      274+r+(issue i+s-(274+r))=issue i+s ∧
      site n i+r+↑(issue i+s-(274+r):Nat)=port n i+s := by rw [place];omega
  have e := w 0
  have f := w 2
  rw [(k 0).1,(k 0).2,Nat.add_zero,Int.natCast_zero,Int.add_zero] at e
  rw [(k 2).1,(k 2).2] at f
  have tr := arrives u v g b
  simp only [Prod.mk.injEq] at tr
  have l := tr.2.2.2
  exact ⟨e.1.trans (congrArg Bool.not l.1),f.1.trans (congrArg Bool.not l.2),e.2⟩

theorem earlier (x : Row) (n i j : Nat) (l : j<i) (r : Nat) (h : r≤9)
    (s : Nat) (e : s≤6) (k : Int) (a : -20≤k) :
    run (changed x n i r) (issue j+s-(274+r)) (port n j+k)=run x (issue j+s) (port n j+k) := by
  have p := path x (274+r) (site n i+r) (issue j+s-(274+r))
  have t := time j
  rw [Nat.add_sub_of_le (by omega)] at p
  apply p.2
  rw [place]
  have m := monotone l
  unfold site;omega

end Rule30.TrackAcre
