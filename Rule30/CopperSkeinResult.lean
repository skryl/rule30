import Rule30.CopperSkeinSource

/-! An all-time two-sample receiver on both ordinary and diagnostic orbits. The alarm is equivalent to exhaustion on the specified Lace inputs. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo hiding State
open ForwardLoom.Bobbin.Fifo.Lace (Pairs tag)

def stops (u : Pairs) := Depth.stops (Lace.start u)
def atTime (u : Pairs) := date (2*u.length)+15

def correct (r : Nat → Row) (u : Pairs) :=
  (stops u ↔ report r) ∧ (stops u → first r (atTime u)) ∧ (¬stops u → ¬report r)

theorem accepts (u : Pairs) : (commands u).foldl applyTo .first=.first ↔ stops u := by
  rw [stops,Depth.stops,Lace.equality,passes,Weft.accept]
  simp

theorem ordinary (u : Pairs) : correct (live u) u := by
  have q := Weft.vertical (commands u) .first
  rw [width] at q
  rw [correct,live,masks,start,atTime,←accepts]
  refine ⟨⟨fun z => ⟨_,(q.1 z).1⟩,?_⟩,q⟩
  exact fun r => Classical.byContradiction fun e => q.2 e r

theorem changed {p : Pairs} (g : Lace.same p) (v : Pairs) (a b : Bool) :
    let u := tag p v a b
    correct (afterEdit u p) (tag p v (!a) b) := by
  dsimp only
  have q := arm (pre p a) (stem p a).2 (test b) (commands v) a (readPin g a)
  dsimp only [demo] at q
  rw [loc,(stem p a).1] at q
  rw [correct,afterEdit,trial,masks,start,front,atTime,←(schedule p v a b).1,←accepts,
    front,List.foldl_append,readPin g]
  refine ⟨⟨fun z => ⟨_,(q.1 z).1⟩,?_⟩,q⟩
  exact fun r => Classical.byContradiction fun e => q.2 e r

theorem detail {p : Pairs} (g : Lace.same p) (v : Pairs) (a b : Bool) :
    stops (tag p v a b) ↔ a=b ∧ Lace.same v := by
  rw [←accepts,front,List.foldl_append,readPin g,List.foldl_cons,passes,Weft.accept]
  apply and_congr _ Iff.rfl
  cases a <;> cases b <;> decide

/-- If every other pair agrees, the one-cell edit decides whether the receiver ever fires. -/
theorem reverse {p v : Pairs} (g : Lace.same p) (h : Lace.same v) (a b : Bool) :
    let u := tag p v a b
    (report (live u) ↔ a=b) ∧ (report (afterEdit u p) ↔ a≠b) := by
  dsimp only
  rw [←(ordinary _).1,←(changed g v a b).1,detail g,detail g,and_iff_left h,and_iff_left h]
  cases a <;> cases b <;> decide

/-- When the second input is high the edit changes both the actual third-turn
write decision and the eventual alarm in opposite directions. -/
theorem phaseFour {p v : Pairs} (g : Lace.same p) (h : Lace.same v) (a : Bool) :
    let u := tag p v a true
    let y := afterEdit u p
    writes (live u) u p ∧ writes y (tag p v (!a) true) p ∧
    beforeBit (live u) u p=a ∧ beforeBit y u p=(!a) ∧
    afterBit (live u) u p=(!a) ∧ afterBit y u p=a ∧
    (report (live u) ↔ a=true) ∧ (report y ↔ a=false) := by
  have t := unedited g v a true
  have z := edited g v a true
  have q := reverse g h a true
  have r := heads g v a true
  exact ⟨r.1,r.2,t.1,z.1,by simpa using t.2.2,by simpa using z.2.2,q.1,
    by simpa using q.2⟩

end Rule30.Copper.Skein
