import Rule30.ForwardLoomHistoryLive

/-! The physical template is exactly the board obtained by
putting the full raw input on a Queue with a calibrated stride. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout)
open Duel (raw)

open Sync (factor odd origin ticks multiple supplied)

def canonical (m n : Nat) (b : Bool) := (plan m n).desk (origin m n b)
def clock (m n : Nat) (b : Bool) :=
  (canonical m n b).sped (factor m n b) (odd m n b) (launch 0 (raw m n b))

variable (m n : Nat) (b : Bool)

theorem placement : (plan m n).Aligned b (origin m n b) := by
  have e := Sync.placement m n b
  rw [Layout.Aligned,
      show (plan m n).age=(Sync.plan m n).age from rfl,
      show (plan m n).address=(Sync.plan m n).address from rfl]
  exact e

theorem active : start m n b=(clock m n b).x := by
  rw [installed,(plan m n).identical b (aligned m n b) (placement m n b) (enough m n)]
  have u : ∀ (p : CTS.Program) (s : Layout p) (e : Nat),s.start e=(s.desk e).x :=
    fun _ _ _ => rfl
  have v : ∀ (c : Clock) (f : Nat) (h : f%2=1) (e : Nat),(c.sped f h e).x=c.x :=
    fun _ _ _ _ => rfl
  rw [clock,v,canonical]
  exact u program (plan m n) (origin m n b)

theorem loaded : (clock m n b).Loaded program :=
  (canonical m n b).stillLoaded _ _ _ ((plan m n).loaded _)

theorem timing :
    (clock m n b).P*(Duel.plan m n b).age=ticks (Duel.size m n) := by
  change (seed program).P*factor m n b*(Duel.plan m n b).age=_
  rw [Nat.mul_assoc,multiple,ticks,supplied]

theorem tap : (clock m n b).tap ((plan m n).address+1)+↑(ticks (Duel.size m n))=
    (plan m n).tap := by
  rw [clock,Clock.sameTap]
  exact (plan m n).position _

open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed)

theorem moving (i : Nat) (h : Focus.Path.live program (raw m n b) (i+1)) :
    let c := clock m n b
    let z := elapsed program (raw m n b) i
    let s := state program (raw m n b) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row z) d ↔ d=t) ∧
        z+t=elapsed program (raw m n b) (i+1) ∧ c.State (CTS.next s) (z+t) :=
  Focus.Path.move (loaded m n b) rfl h

theorem endpoint :
    let s := plan m n
    let c := clock m n b
    let z := (Duel.plan m n b).age
    let a := state program (raw m n b) (Duel.index m n)
    c.State a z ∧ c.parse (c.row z) s.address a.tape=true ∧
      c.P*z=ticks (Duel.size m n) ∧ c.tap (s.address+1)+↑(ticks (Duel.size m n))=s.tap ∧
      snapshot m n b (ticks (Duel.size m n)) s.tap=c.row z (c.tap (s.address+1)) ∧
      a.tape=Duel.payload m n b := by
  dsimp only
  have g := Focus.Path.reaches (Duel.valid m n b)
  refine ⟨⟨_,g.1,?_⟩,?_,timing m n b,tap m n b,?_,?_⟩
  · rw [Duel.age];exact g.2
  · rw [Duel.generated]
    exact ((clock m n b).parsed (Duel.arrival m n b) ..).mpr ⟨rfl,rfl⟩
  · rw [snapshot,active,Rotor.Front.Pair.Compass.Queue.Fast.Clock.row,
      Ruler.frame,timing,tap]
  rw [Duel.generated];rfl

end Rule30.SparseTag.History
