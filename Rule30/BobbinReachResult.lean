import Rule30.BobbinReachCut

/-! One physical ray, many possible edit times, a unique final chance to reverse the verdict. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

def flip (t : Nat) := QueueVeto.Frontier.Trace.edit (Pin.row true true)
    t (Pin.point t Pin.pin)

theorem follows (l : t≤Pin.returnDate true) :
    Rightmost (Pin.view (flip t (Pin.returnDate true)) (Pin.returnDate true))
      (Pin.moving true true 3) Pin.pin := by
  let z := original t
  let s := Pin.point t Pin.pin
  have f : Rightmost (CyclicScan.Duet.change z s true) z s := by
    constructor
    · rw [CyclicScan.Duet.change.bit,Bool.xor_true];simp
    exact fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)
  have g := f.after (Pin.returnDate true-t)
  unfold z s original at g
  rw [←run_add,Nat.add_sub_of_le l,
    show Pin.point t Pin.pin+↑(Pin.returnDate true-t)=Pin.point (Pin.returnDate true) Pin.pin by
      unfold Pin.point;omega] at g
  rw [flip,QueueVeto.Frontier.Trace.edit,if_neg (by omega),Pin.moving,(Pin.timing true).2.1]
  exact ⟨g.1,fun _ e => g.2 _ (by unfold Pin.point;omega)⟩

theorem distinction (l : Pin.gate≤t) (h : t≤Pin.returnDate true) :
    let s := Pin.returnDate true
    let j := Pin.point s Pin.pin
    original s j=false ∧ flip t s j=true ∧
      (∀ i v,¬Pin.parse true true 3 (flip t s) i (true::v)) ∧
      ((∃ n,Watched.alarm.fires (flip t n)) ↔ t=Pin.gate) := by
  have f := follows h
  have b := (Pin.returns true).2
  have a := Bool.eq_not_of_ne f.1
  rw [b] at a
  have g := f
  rw [Pin.seen] at g
  rw [Pin.moving,(Pin.timing true).2.1] at b
  refine ⟨b,a,?_,last l⟩
  intro i v
  have p := Pin.date _ _ (Pin.threeLive true)
  rw [(Pin.firstBirth true).2] at p
  rw [Pin.parse,(Pin.timing true).2.1]
  apply Queue.Binary.noHead (c:=Pin.clock true true) (n:=Pin.elapsed true true 3) (j:=3)
    (v:=false::false::false::false::Y) (head:=true) p
  rw [show 3+1=4 by decide,Pin.tapped]
  exact g

theorem all (l : 2≤i) (h : k<(Pin.tape i).length) :
    Pin.edge<Pin.site i k ∧
      Pin.changed i k (Pin.time true true (i+k)) (Pin.site (i+k) 0)≠
        Pin.actual (i+k) (Pin.site (i+k) 0) ∧
      ∀ n,¬Watched.alarm.fires (Pin.changed i k n) := by
  have q := (Pin.arrives (show i≤i+k by omega)).1
  rw [Nat.add_sub_cancel_left] at q
  exact ⟨allOutside l h,q,allSilent l h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
