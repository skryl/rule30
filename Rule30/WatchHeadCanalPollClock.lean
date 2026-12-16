import Rule30.WatchHeadCanalPollLocal
import Rule30.WatchHeadCanalMeterThirteenSource

/-! One stationary Thirteen queue on an unmodified clock.
Only the three possible flips at the source carry data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
open Repetition (vote)
open Meter.Thirteen (Admitted Released Active)

def post (n : Nat) : Int := 533*↑n
def laps (n : Nat) := 12+129*n
variable {x : Row} {a b c : Bool} {n : Nat}

theorem align (n : Nat) (t : Nat) : sea (post n) t=sea 0 t := by
  funext i
  rw [sea,sea,show (post n-i)%533=(0-i)%533 by unfold post;omega]

theorem Input.accept (u : Input x (post n) a b c) : Admitted x := by
  have g : ∀i≤5, x i=sea 0 11 i := by
    intro i h
    rw [u _ (by unfold post;omega),row,change,align,
      if_neg (by unfold post;omega),if_neg (by unfold post;omega),
      if_neg (by unfold post;omega),Bool.xor_false]
  refine ⟨?_,.inr ⟨22,by decide,?_⟩⟩
  · intro i
    rw [g _ (by omega),seaLower]
  intro i h
  rw [g _ (by omega)]
  have k : ∀j : Fin 5,(22:Nat).testBit j.val=sea 0 11 (1+↑j.val) := by decide +kernel
  exact k ⟨i,h⟩

theorem Input.release (u : Input x (post n) a b c) (v : vote a b c=true) :
    Released x (laps n) := by
  have h := u.arrive v (13*n)
  rw [show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at h
  obtain ⟨j,e,r⟩ := u.accept.released h
  rwa [show laps n=j by unfold laps;omega]

theorem active (u : Admitted x) (h : Off x (post n)) : Active x := by
  rcases u.dichotomy with q|⟨j,g⟩
  · exact q
  have k := h (13*n) (13*j)
  rw [show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at k
  exact False.elim (k g.1.1)

theorem Input.refuse (u : Input x (post n) a b c)
    (v : vote a b c=false) (m : (a || b || c)=true) : Active x :=
  active u.accept (u.closed v m)

theorem running (n : Nat) (v : vote a b c=false) : Active (row (post n) a b c) :=
  active (ready _ _ _ _).accept (quiet _ v)

theorem correct (n : Nat) {v : Bool} (h : Repetition.Within v a b c) :
    if v then Released (row (post n) a b c) (laps n)
    else Active (row (post n) a b c) := by
  cases v
  · exact running n h.recovers
  exact (ready _ _ _ _).release h.recovers

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Poll
