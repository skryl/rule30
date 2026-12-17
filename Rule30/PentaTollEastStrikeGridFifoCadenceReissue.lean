import Rule30.PentaTollEastStrikeGridFifoCadenceUnpack

/-! Every input and every dynamic test sample is obtained from the
one-cell recording. Both kinds of queries are certified against the
same measured upper bound. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track.Latch.Fixed (word)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def query (cut m : Nat) (j : Int) (t : Nat) :=
  Sync.date j (power m+8+(-j).toNat+1) t cut

def input (cut m i : Nat) := query cut m (8+↑i) 0
def history (cut m t : Nat) := query cut m (site t-t) t

def present (cut : Nat) (v : Word) (q : Nat → Nat) (l : Nat) :=
  (List.range l).all fun i => decide (q i<cut+v.length)

def restore (cut : Nat) (v : Word) (q : Nat → Nat) (l : Nat) :=
  clip (fun i => play v (q i-cut)) l

theorem restored {cut n : Nat} {f g : Bits} {q : Nat → Nat} (l : Nat)
    (a : ∀i,cut<q i ∧ f (q i)=g i)
    (b : present cut (segment f cut n) q l=true) :
    restore cut (segment f cut n) q l=clip g l := by
  simp only [present,List.all_eq_true,List.mem_range,decide_eq_true_eq,segmentLength] at b
  unfold restore clip
  congr 1
  funext i
  exact (segmentAt f cut n _ (Nat.le_of_lt (a i.val).1) (b _ i.isLt)).trans (a _).2

theorem available (cut : Nat) (f : Bits) (q : Nat → Nat) (l : Nat) :
    ∃k,∀n,k≤n → present cut (segment f cut n) q l=true := by
  obtain ⟨k,e⟩ := boundedList ((List.range l).map q)
  refine ⟨k,?_⟩
  intro n b
  simp only [present,List.all_eq_true,decide_eq_true_eq,segmentLength]
  intro i a
  have := e (q i) (List.mem_map.mpr ⟨i,a,rfl⟩)
  omega

def configure (cut m : Nat) (v : Word) : Settings :=
  let w := unpack Track.Latch.Fixed.P (restore cut v (input cut m) (amount m))
  ⟨Track.Latch.Fixed.P,w,8,3670016⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem actual (cut m : Nat) (l : Entry.border p s≤m) (j : Int) (t : Nat) :
    cut<query cut m j t ∧
    recording p s (query cut m j t)=run (fixedBoard p s).x t (j+↑t) := by
  let e := power m+8+(-j).toNat+1
  obtain ⟨a,b,c,v,h⟩ := Sync.route j e t cut
  refine ⟨a,?_⟩
  change Sync.trace (fixedBoard p s).x (Sync.date j e t cut)=_
  rw [Sync.trace,Sync.site,if_neg (by omega),if_pos b,c,h]
  apply repeats
  have u : (settings (fixedBoard p s)).d=8 := by
    dsimp only [settings,fixedBoard,board]
  rw [u]
  unfold e
  have := enough p s m l
  omega

theorem tape (cut m t : Nat) (l : Entry.border p s≤m)
    (b : present cut (segment (recording p s) cut t) (input cut m) (amount m)=true) :
    configure cut m (segment (recording p s) cut t)=settings (fixedBoard p s) := by
  have u (j : Nat) : cut<input cut m j ∧
      recording p s (input cut m j)=(fixedBoard p s).x (8+↑j) := by
    have a := actual p s cut m l (8+↑j) 0
    rw [Int.natCast_zero,Int.add_zero,run] at a
    exact a
  unfold configure
  rw [restored _ u b,captured p s m l]
  dsimp only [fixedBoard,settings,board]

theorem past (cut m t k : Nat) (l : Entry.border p s≤m)
    (b : present cut (segment (recording p s) cut t) (history cut m) k=true) :
    restore cut (segment (recording p s) cut t) (history cut m) k=clip (trace (fixedBoard p s).x) k := by
  refine restored k ?_ b
  intro i
  have a := actual p s cut m l (site i-i) i
  rw [Int.sub_add_cancel] at a
  exact a

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
