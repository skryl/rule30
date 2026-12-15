import Rule30.CompassBellCrestTempoFieldCarryAltoSchedule

/-! Selector, operand and mark use three fixed columns. The selector chooses whether to wait one tick or three for the operand and mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def ask (r : Nat → Row) (t : Nat) := Ping.atSite r t
def follow (r : Nat → Row) (t : Nat) (i : Int) := r (t+delay (ask r t)) i
def Read (r : Nat → Row) (t : Nat) (a b : Bool) :=
  shot r t ∧ ask r t=a ∧ follow r t (-8730)=b ∧ follow r t (-8722)=(a&&b)

variable {r : Nat → Row} {s : Bool} {n t k i : Nat}

theorem table (s : Bool) : ∀i : Fin 3,
    let p := 12+5*i.val
    let a := Trill.first (!s) i.val
    let b := Trill.second i.val
    beat s (p%14)=a ∧ Mast.west ((p+delay a)%14) 7=b ∧
    (Mast.fixed s ((p+delay a)%14)).testBit 0=(a&&b) := by
  cases s <;> decide +kernel

theorem Covered.read (h : Covered r n s) (j : Nat) :
    Read r (stamp n j) (Trill.first (!s) (j%3)) (Trill.second (j%3)) := by
  let a := Trill.first (!s) (j%3)
  let u := 55+window+14*(j/3)+5*(j%3)
  have l : 90≤u := by unfold u window period;omega
  have e : stamp n j=Recur.anchor n+u := by unfold stamp origin u;omega
  have g := table s ⟨j%3,by omega⟩
  dsimp only at g
  have p (d : Nat) : phase (u+d)=(12+5*(j%3)+d)%14 := by
    unfold phase u window period;omega
  have q : ask r (stamp n j)=a := by
    rw [ask,e,h.2.atSite,h.2.1.stable (by omega),show phase u=(12+5*(j%3))%14 from p 0]
    exact g.1
  have m := h.2.1.steady (t:=u+delay a) (by omega)
  rw [p] at m
  refine ⟨(h.shot _).mpr ⟨_,rfl⟩,q,?_⟩
  rw [follow,follow,q,e,Nat.add_assoc]
  have f := m.1 7
  have d := fixed m 0 (by decide)
  rw [h.2.location] at f d
  exact ⟨f.trans g.2.1,d.trans g.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
