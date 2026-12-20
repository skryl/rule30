import Rule30.HiddenFollowWanderStation
import Rule30.HiddenFollowWanderSpeed

/-!
Where the two possible step sizes have a common multiple, the two
paths hit the exact same physical station. The bit is the first
cell of its first marker. No incoming date or speed is required.
-/
namespace Rule30.HiddenFollow.Phase.Wander.Speed
open Loop.Refire (East)
open Tally (Placed mark)

def gate (n : Nat) : Int := -503-70380*↑n
def date (d : Bool) (n : Nat) := 1909+(if d then 207585 else 213762)*n

theorem access (a b c : Bool) (n : Nat) :
    Placed (source a b c) (-1737) 3 (code (line n)++[.sample]) := by
  rw [rotate]
  refine ⟨(Tally.installed _ _ _ [.sample]).1,?_⟩
  exact installed (j:=-2931) (p:=16) (west a b c) n

theorem watch (a b c : Bool) (n : Nat) :
    let d := !((a || b) && c)
    Path.Report (source a b c) (gate (n+1)) (date d (n+1)) d := by
  let d := !((a || b) && c)
  let k := (if d then 45 else 46)*(n+1)
  have f : East (source a b c) (-1737) (Bridge.word a b c) := by
    intro i
    rw [source,Tally.untouched _ _ _ _ _ (.inr (by omega)),Bridge.source,if_pos (by omega),
      show (-1737+↑i+1737:Int).toNat=i by omega]
  have w : ∀ e : Bool, 1409+12*e.toNat+mark (Bridge.enter e)=1909 := by decide
  have v : ∀ e, Tap.value (Bridge.enter e)=(!e) := by decide
  have q : 1909+time d (line k)=date d (n+1) := by
    rw [(zone d k).1,date]
    unfold k rate
    cases d <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega
  have g : (-1737:Int)-↑(space (line k))-675+↑(date d (n+1))=gate (n+1) := by
    rw [(zone d k).2.2,date,gate]
    unfold k
    cases d <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega
  have e := station (Bridge.launch f) (access a b c k)
    (r:=date d (n+1)) (by rw [w,v];exact q) g (by unfold gate;omega)
  rw [v] at e
  change Path.Report _ _ _ (value d (line k)) at e
  rwa [(zone d k).2.1] at e

end Rule30.HiddenFollow.Phase.Wander.Speed
