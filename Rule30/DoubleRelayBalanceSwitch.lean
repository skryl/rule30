import Rule30.DoubleRelayBalanceProgram

/-!
One physical intervention in any stored digit of a silent trajectory
releases the detector, with an exact first time. This includes
the two actual +34 writes, even arbitrarily far before contact.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler

def date (r i : Nat) := 512*r+13+i
def position (r t i : Nat) : Int := (t:Int)-512*(r:Int)+loc i
def changedRow (x : Row) (r t i : Nat) :=
  Recurrent.toggle (run x t) (position r t i)

variable {x : Row} {r t i : Nat}

theorem afterContact (r i : Nat) : Stripe (run (seed r r) (date r i)) := by
  have h : Dock (run (seed r r) (512*r)) (remain r r) 0 := (setup (loaded r) r).arrival
  rw [origin] at h
  rw [date,run_add,run_add]
  exact (calibrated h).many _

theorem spreads (x : Row) (r t i n : Nat) :
    Rightmost (run (changedRow x r t i) n) (run x (t+n)) (position r t i+n) := by
  have p : Rightmost (changedRow x r t i) (run x t) (position r t i) := by
    refine ⟨(Recurrent.toggle_one _ _ _).mpr rfl,?_⟩
    intro j hj
    rw [changedRow,Recurrent.toggle,if_neg (by omega)]
  rw [run_add]
  exact p.after n

theorem beforeHit (ok : t≤date r i) (p : ∀ s<date r i, ¬alarm.fires (run x s))
    (n : Nat) (l : n<date r i-t) : ¬alarm.fires (run (changedRow x r t i) n) := by
  intro v
  apply p (t+n) (by omega)
  intro j
  rw [←(spreads x r t i n).2 _ (by
    rw [show alarm.start=12 by rfl]
    unfold position loc
    unfold date at ok l
    omega)]
  exact v j

theorem released (r t i : Nat) (ok : t≤date r i) :
    First (changedRow (seed r r) r t i) (date r i-t) := by
  have p : ∀ s<date r i, ¬alarm.fires (run (seed r r) s) :=
    fun s _ v => (compare r r).mp ⟨s,v⟩ rfl
  refine ⟨?_,beforeHit ok p⟩
  have e := spreads (seed r r) r t i (date r i-t)
  rw [Nat.add_sub_of_le ok,show position r t i+↑(date r i-t:Nat)=12 by
    unfold position loc date;unfold date at ok;omega] at e
  exact report (afterContact _ _) e

/-- If the original first hit is at this tap, the same edit defers
the report. It need not preserve the higher digits. -/
theorem deferred {y k m : Nat} (d : difference r y=2^k*(2*m+1))
    (ok : t≤date r (clock.tap k)) (n : Nat) (l : n≤date r (clock.tap k)-t) :
    ¬alarm.fires (run (changedRow (seed r y) r t (clock.tap k)) n) := by
  obtain ⟨g,v⟩ := timing d
  by_cases a : n<date r (clock.tap k)-t
  · exact beforeHit ok v n a
  have z : run (seed r y) (date r (clock.tap k)) 12=false := g ⟨0,by decide⟩
  intro f
  have p : run (changedRow (seed r y) r t (clock.tap k)) n 12=false := f ⟨0,by decide⟩
  have u := (spreads (seed r y) r t (clock.tap k) n).1
  rw [show t+n=date r (clock.tap k) by omega,show position r t (clock.tap k)+(n:Int)=12 by
    unfold position loc;unfold date at a l ok;omega,p,z] at u
  exact u rfl

theorem writes (r j : Nat) (h : j<r) :
    First (changedRow (seed r r) r (512*j+34) 0) (512*(r-j)-21) ∧
    First (changedRow (seed r r) r (512*j+34) 1) (512*(r-j)-20) := by
  have a := released r (512*j+34) 0 (by unfold date;omega)
  have b := released r (512*j+34) 1 (by unfold date;omega)
  rw [show date r 0-(512*j+34)=512*(r-j)-21 by unfold date;omega] at a
  rw [show date r 1-(512*j+34)=512*(r-j)-20 by unfold date;omega] at b
  exact ⟨a,b⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
