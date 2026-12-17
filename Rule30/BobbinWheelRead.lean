import Rule30.BobbinWheelRelay

/-! At every sweep the second stage consists of a fresh operand
followed by all selected relay heads. A replacement anywhere in
either part affects the response by its net number of high cells. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def output (n d b k : Nat) := site n (scaleAt n d b) k
def answers (x : Word) (j n d b z : Nat) :=
  ∀k≤n/3,Write x (j+output n d b k) 2 (decide (z=k))

def second (x : Word) (j n d b m : Nat) (v : Page) :=
  let u := line source x j
  let p := pins n d b v
  let k := j+u.length
  marked u p (signals d m v) ∧
  Tally.writes x j p (signals d m v) ∧ answers x k (n+1) d b (mass v+m) ∧
  ∀z : Word,z.length=v.length+extent d → total z≤(n+1)/3 →
    let u' := patch u p z
    (∃y,line source y j=u') ∧ ∀y,line source y j=u' →
      Tally.writes y j p z ∧ answers y k (n+1) d b (total z)

variable {v : Page} {d m b n j : Nat} {x z : Word}

theorem transmit (e : phase j=4) (g : v.length=b+m) (h : m≤d) (l : d≤n/3)
    (p : z.length=v.length+extent d) (r : total z≤(n+1)/3)
    (q : line source x j=patch (page n d v) (pins n d b v) z) :
    Tally.writes x j (pins n d b v) z ∧
      answers x (j+(page n d v).length) (n+1) d b (total z) := by
  obtain ⟨c,t⟩ := wired g h l
  obtain ⟨a,y,w⟩ := changed g h l p
  rw [page,Tally.before t] at q
  refine ⟨Tally.writePage e q (Tally.wider a _) c,?_⟩
  have f := advance e q (Weft.joined y (Trit.transfer _ _))
  rw [List.length_append,Tally.same,←List.length_append] at f
  intro k u
  have z := probe w r u []
  rw [List.append_nil] at z
  exact Gate.readAt f.1 f.2 z

theorem computes (e : phase j=4) (g : v.length=b+m) (h : m≤d) (l : d≤n/3)
    (r : mass v+m≤(n+1)/3) (q : line source x j=page n d v) :
    second x j n d b m v := by
  have f := Tally.wider (wired g h l).2 (layer group n)
  have y := transmit e g h l (channels v d m) (by rw [number v h];exact r)
    (q.trans (Tally.identity f).symm)
  rw [number v h] at y
  unfold second
  rw [q]
  exact ⟨f,y.1,y.2,fun _ p t => ⟨⟨_,(Fifo.Spool.restart _ _ 0).1⟩,fun _ a =>
    transmit e g h l p t a⟩⟩


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
