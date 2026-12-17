import Rule30.BobbinWheelBank

/-! The relay counts last sweep's fourth cells. Together with the
new fourth cells their sum is the exact displacement of the next
target. Any replacement signals act by the same law. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def extent (d : Nat) := (Tally.list d).length
def strip (d : Nat) := stack (extent d)
def bank (n d : Nat) (v : Page) := enc v++layer (strip d) n
def page (n d : Nat) (v : Page) := bank n d v++layer group n
def scaleAt (n d b : Nat) := b+scale n*extent d
def pins (n d b : Nat) (v : Page) := positions v++probes n b (Tally.list d)
def signals (d m : Nat) (v : Page) := digits v++Tally.votes m (Tally.list d)

variable {v : Page} {d m b n : Nat} {z : Word}

theorem number (v : Page) (h : m≤d) : total (signals d m v)=mass v+m := by
  rw [signals,Tally.combine,Tally.count,if_pos h]
  rfl

theorem channels (v : Page) (d m : Nat) : (signals d m v).length=v.length+extent d := by
  rw [signals,List.length_append,all,Tally.sizeVotes]
  rfl

theorem wired (g : v.length=b+m) (h : m≤d) (l : d≤n/3) :
    clean (pins n d b v) ∧ marked (bank n d v) (pins n d b v) (signals d m v) := by
  have e := Tally.small l
  have s := Nat.le_trans h l
  constructor
  · rw [pins,positions,g]
    exact ordered e s _
  exact join (Tally.wider (known v) _) (found e s (by rw [Alphabet.size,g]))

theorem progress (v : Page) (n d : Nat) :
    Maps (bank n d v) (bank (n+1) d (shift v)) ∧
    Maps (page n d v) (page (n+1) d (shift v)) := by
  have e : Maps (bank n d v) (bank (n+1) d (shift v)) := Weft.joined (step _) (Trit.transfer _ _)
  exact ⟨e,Weft.joined e (Trit.transfer _ _)⟩

theorem displacement (g : v.length=b+m) (n d : Nat) :
    Tally.size (bank n d v)=5*(scaleAt (n+1) d b+(mass v+m)) := by
  have y : Tally.out 4 (bank n d v)=_ := (progress v n d).1.2
  rw [Tally.size,y,bank,List.length_append,Alphabet.size,strip,size,(regular v).2.2.2,g,scaleAt]
  omega

theorem changed (g : v.length=b+m) (h : m≤d) (l : d≤n/3)
    (p : z.length=v.length+extent d) :
    let u := patch (bank n d v) (pins n d b v) z
    marked u (pins n d b v) z ∧
    Maps u (Tally.out 4 u) ∧ (Tally.out 4 u).length=5*(scaleAt (n+1) d b+total z) := by
  obtain ⟨c,t⟩ := wired g h l
  have q := p.trans (channels v d m).symm
  refine ⟨Tally.changed c t q,Tally.edited (progress v n d).1 _ _,?_⟩
  have y := Tally.shift c t q
  rw [displacement g,number _ h] at y
  unfold Tally.size at y
  omega


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
