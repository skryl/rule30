import Rule30.WatchHeadCanalStemTable

/-! Changing the upper program preserves every lower moving
cell and all clock tap addresses on the full infinite orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Ruler (frame)
open Fast (Clock)

structure Base where
  c : Clock
  period : c.P=2
  top : ∃ k, Header c.x c.d k

namespace Base
variable (b : Base) (k z : Nat)

def row := replace b.c.x b.c.d k

theorem agree : Match (b.row k) b.c.x b.c.d :=
  ⟨fun i h => by rw [row,replace,if_pos h],⟨k,fresh _ _ k⟩,b.top⟩

def clock : Clock where
  x := b.row k
  d := b.c.d
  P := 2
  E := b.c.E
  B := b.c.B
  H := (fresh _ _ k).clock
  L := by
    intro j
    have u := (b.agree k).same 0 (b.c.d-↑(b.c.B j)) (by omega)
    rw [Ruler.origin,Ruler.origin] at u
    rw [(b.agree k).same _ _ (by omega),u,show 2*2^j=b.c.P*2^j by rw [b.period]]
    exact b.c.L j

theorem address (j : Nat) : (b.clock k).tap j=b.c.tap j := by
  have e : (b.clock k).delta j=b.c.delta j := by
    funext i
    have u := (b.agree k).same 0 (b.c.d-↑i) (by omega)
    rw [Ruler.origin,Ruler.origin] at u
    change (frame (b.row k) (2*2^j) (b.c.d-↑i) ^^ b.row k (b.c.d-↑i))=_
    rw [(b.agree k).same _ _ (by omega),u,show 2*2^j=b.c.P*2^j by rw [b.period]]
    rfl
  rw [Clock.tap,Clock.distance,e]
  rfl

theorem paired : Two.Paired (b.clock k) b.c := by
  refine ⟨rfl,b.period,rfl,b.address k 1,?_⟩
  intro i l
  have e := (b.agree k).same 0 i (by change i≤b.c.d at l;omega)
  rw [Ruler.origin,Ruler.origin] at e
  exact e

theorem taps (j t : Nat) :
    (b.clock k).row t ((b.clock k).tap j)=b.c.row t (b.c.tap j) := by
  rw [b.address,Clock.row,Clock.row,b.period]
  exact (b.agree k).same (2*t) _ (by unfold Clock.tap;omega)

theorem loaded (p : Nat) : (b.clock (p+k)).Loaded (prog p (data k z)) := by
  unfold Clock.Loaded
  rw [raw,splice,Clock.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i l h
  rw [List.getElem_ofFn,loadedAt]
  change frame (b.row (p+k)) 1 (b.c.d+1+↑i)=_
  rw [show b.c.d+1+↑i=b.c.d+↑(i+1:Nat) by omega]
  exact (fresh _ _ (p+k)).cycle 1 _

theorem atRead (i : Nat) :
    run (b.row k) 1 (b.c.d+↑i+1)=field k true i :=
  (fresh _ _ k).cycle 1 _

theorem bounded (i : Int) (h : b.c.d+↑(2*k+3:Nat)<i) : b.row k i=false := by
  rw [row,replace,if_neg (by omega),field,if_neg (by omega)]
  exact decide_eq_false (by omega)

theorem high : b.row k (b.c.d+↑(2*k+3:Nat))=true := by
  rw [row,fresh]
  simp [field]

end Base
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
