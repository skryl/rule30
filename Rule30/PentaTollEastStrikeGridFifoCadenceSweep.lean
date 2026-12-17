import Rule30.PentaTollEastStrikeGridFifoCadenceVisit

/-! Late acquisition of arbitrary raw cells and of the virtual
reader's two input streams. Only the speed-two path is measured. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def query (cut m : Nat) (j : Int) (t : Nat) :=
  visit j t (2^(Bare.power m+8+(-j).toNat+1)) cut

def input (cut m i : Nat) := query cut m (8+↑i) 0
def history (cut m t : Nat) := query cut m (Reader.site t-t) t

def configure (cut m : Nat) (v : Word) : Settings :=
  let w := Bare.unpack Track.Latch.Fixed.P (Bare.restore cut v (input cut m) (Bare.amount m))
  ⟨Track.Latch.Fixed.P,w,8,3670016⟩

def assess (cut m : Nat) (v : Word) :=
  Bare.present cut v (input cut m) (Bare.amount m) &&
    ((List.range (v.length+1)).any fun k =>
      Bare.present cut v (history cut m) k &&
      Bare.test (configure cut m v) (Bare.restore cut v (history cut m) k))

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem actual (cut m : Nat) (l : Entry.border p s≤m) (j : Int) (t : Nat) :
    cut<query cut m j t ∧
    recording p s (query cut m j t)=run (fixedBoard p s).x t (j+↑t) := by
  let e := Bare.power m+8+(-j).toNat+1
  obtain ⟨a,b⟩ := arrives j t (2^e) cut (Nat.two_pow_pos _)
  refine ⟨a,?_⟩
  change sample move (fixedBoard p s).x (visit j t (2^e) cut)=_
  rw [sample,b,Ruler.frame,visit]
  apply repeats
  have u : (settings (fixedBoard p s)).d=8 := by
    dsimp only [settings,fixedBoard,board]
  rw [u]
  unfold e
  have := Bare.enough p s m l
  omega

theorem cell (cut m : Nat) (l : Entry.border p s≤m) (i : Int) (t : Nat) :
    let v := query cut m (i-t) t
    cut<v ∧ recording p s v=run (fixedBoard p s).x t i := by
  have u := actual p s cut m l (i-t) t
  rwa [Int.sub_add_cancel] at u

theorem tape (cut m t : Nat) (l : Entry.border p s≤m)
    (b : Bare.present cut (segment (recording p s) cut t) (input cut m) (Bare.amount m)=true) :
    configure cut m (segment (recording p s) cut t)=settings (fixedBoard p s) := by
  have u (j : Nat) : cut<input cut m j ∧
      recording p s (input cut m j)=(fixedBoard p s).x (8+↑j) := by
    have a := actual p s cut m l (8+↑j) 0
    rw [Int.natCast_zero,Int.add_zero,run] at a
    exact a
  unfold configure
  rw [Bare.restored _ u b,Bare.captured p s m l]
  dsimp only [fixedBoard,settings,board]

theorem past (cut m t k : Nat) (l : Entry.border p s≤m)
    (b : Bare.present cut (segment (recording p s) cut t) (history cut m) k=true) :
    Bare.restore cut (segment (recording p s) cut t) (history cut m) k=
      clip (Reader.trace (fixedBoard p s).x) k :=
  Bare.restored k (fun i => cell p s cut m l (Reader.site i) i) b

theorem correct (cut m t : Nat) (h : Entry.border p s≤m)
    (b : assess cut m (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  rw [assess,Bool.and_eq_true,List.any_eq_true] at b
  obtain ⟨l,k,_,g⟩ := b
  obtain ⟨u,e⟩ := Bool.and_eq_true _ _ |>.mp g
  rw [tape p s cut m t h l,past p s cut m t k h u] at e
  exact Bare.positive p s k e

theorem sufficient (cut m : Nat) (h : Entry.border p s≤m) (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃u,∀t,u≤t → assess cut m (segment (recording p s) cut t)=true := by
  obtain ⟨k,b⟩ := Bare.possible p s g
  obtain ⟨d,l⟩ := Bare.available cut (recording p s) (input cut m) (Bare.amount m)
  obtain ⟨v,z⟩ := Bare.available cut (recording p s) (history cut m) k
  refine ⟨k+d+v,?_⟩
  intro t r
  have e := l t (by omega)
  have f := z t (by omega)
  rw [assess,Bool.and_eq_true,List.any_eq_true]
  refine ⟨e,k,List.mem_range.mpr (by rw [segmentLength];omega),?_⟩
  rw [Bool.and_eq_true,tape p s cut m t h e,past p s cut m t k h f]
  exact ⟨f,b⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
