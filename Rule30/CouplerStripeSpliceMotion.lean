import Rule30.CouplerStripeSpliceHeader
import Rule30.BobbinLogicTailPrimeEpochSwitchStripReadback

/-! Read the waiting time as a persistent change of two adjacent
physical cells, for every later offset. It is independent of all
cells to the east of the computed bit. -/
namespace Rule30.WriteChain.Splice
open Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def aligned (x : Row) (i : Nat) :=
  x (2*↑i+1)=false ∧ x (2*↑i+2)=true


theorem moving {v : Word} {t n : Nat} (h : normal v)
    (d : Delay (evolve v t) n) (a : 0<n) (u : Nat) :
    aligned (run (seed v) (t+u)) (place v t) ↔ n≤u := by
  have b := running v (t+u)
  rw [place_add] at b
  by_cases l : n≤u
  · have g := Nat.lt_of_lt_of_le (d.moved a) (place_mono _ l)
    rw [aligned,b.1 _ (by omega),b.1 _ (by omega),low,alternating.two,high]
    exact ⟨fun _ => l,fun _ => ⟨rfl,rfl⟩⟩
  rw [d.before (by omega : u<n),Nat.add_zero] at b
  have p := b.first (h.always _)
  rw [low,alternating.two,high] at p
  exact ⟨fun e => False.elim (p.elim (fun q => q e.1) (fun q => q e.2)),
    fun q => False.elim (l q)⟩

def pause (b : Bool) : Nat := if b then 8 else 4
def clock (j : Nat) := 4+2*j

def state (m j : Nat) (b : Bool) (v : Word) :=
  stock (steps m-j) b (body b (reply b v) j)

theorem count (m : Nat) (b : Bool) (v : Word) (j : Nat) (l : j≤steps m) :
    let u := arm m b v
    evolve u (clock j)=state m j b v ∧ place u (clock j)=5+j ∧
    rewind (state m j b v) (clock j)=u := by
  dsimp only
  have e : evolve (arm m b v) (clock j)=state m j b v := by
    rw [clock,add,start,countdown _ _ _ l];rfl
  refine ⟨e,?_,?_⟩
  · rw [clock,place_add,stamp,start,countPlace _ _ _ l]
  rw [←e,roundTrip (stamped _ _ _).1]

theorem release (m : Nat) (b : Bool) (v : Word) (j : Nat) (l : j≤steps m) (d : Nat) :
    aligned (run (seed (arm m b v)) (clock j+d)) (5+j) ↔
      (if j=steps m then pause b else 2)≤d := by
  have p := (zeroTest (steps m) b (reply b v) l).2.2
  have g : Delay (evolve (arm m b v) (clock j)) (if j=steps m then pause b else 2) := by
    rw [clock,add,start]
    exact p
  rw [←(count m b v j l).2.1]
  exact moving (stamped _ _ _).1 g (by split <;> cases b <;> decide) d

end Rule30.WriteChain.Splice
