import Rule30.ForwardLoomBarrierPatch

/-! On a sensitive positive input, flip only the posting pin.
At the original first marked time, edit a finite exterior
interval to give the external reader a complete tape with the
same marked head and all except the last two tape cells. There
is still no alarm. This is an intervention, not an encoding. -/
namespace Rule30.SparseTag.Posting
open ForwardLoom
open Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Focus.Path (state)
open Offset (raw chosen)

variable (d m n : Nat) (b : Bool) {i : Nat}

def baseline (k : Nat) :=
  run (edit d m n b) (Record.stamp (raw (d+1) m n b) k-(station d m n).ticks)

def patched (k : Nat) :=
  let w := raw (d+1) m n b
  Barrier.patch (clock d m n b) (3*k) (short (state program w k).tape)
    (Record.stamp w k) (baseline d m n b k)

def patchedRow (k : Nat) : Row :=
  fun i => patched d m n b k (i+↑(Record.stamp (raw (d+1) m n b) k))

theorem patchBound (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i)
    (r : Int) (e : patched d m n b i r≠baseline d m n b i r) :
    fence d m n<r ∧ r≤(clock d m n b).d+↑(Record.stamp (raw (d+1) m n b) i) := by
  have g := (lengthAtMark d m n b h a).2.2.2
  have p := outside d m n b h a g
  have z := Barrier.range (clock d m n b) (3*i) _ _ (baseline d m n b i) r e
  exact ⟨Int.lt_of_le_of_lt p z.1,z.2⟩

theorem patchRead (i : Nat) :
    let c := clock d m n b
    let w := raw (d+1) m n b
    c.parse (patchedRow d m n b i) (3*i) (short (state program w i).tape)=true :=
  Barrier.read ..

theorem disconnected (h : Mark (state program (raw (d+1) m n b) i))
    (a : Couple.Path target (raw (d+1) m n b) i) (l : chosen m n) :
    let c := clock d m n b
    c.Mark program.size 3 (patchedRow d m n b i) ∧ ¬detector.eventually (patched d m n b i) ∧
      ¬c.Mark program.size 3 (vetoRow d m n b i) ∧ detector.eventually (veto d m n b i) := by
  obtain ⟨f,_,⟨u,g⟩,_⟩ := lengthAtMark d m n b h a
  have p := patchRead d m n b i
  dsimp only at p
  rw [g] at p
  refine ⟨⟨_,u,f,p⟩,?_,?_,vetoAlarm d m n b h a⟩
  · have z : detector.eventually (start d m n b) := (trace d m n b).sound.mpr ⟨i,h⟩
    have t := timely d m n b h
    apply Barrier.silent (x:=edit d m n b) (B:=fence d m n)
      (u:=Record.stamp (raw (d+1) m n b) i-(station d m n).ticks)
      ((station d m n).tested (entry d m n b)) (Int.le_refl _) (by omega)
      _ (((either d m n b).mpr l).mp z)
    intro r hr
    exact Classical.byContradiction fun q => Int.lt_irrefl _ (Int.lt_trans hr (patchBound d m n b h a r q).1)
  rintro ⟨j,v,_,r⟩
  rw [(contrast d m n b h a).2.1 j v] at r
  cases r

end Rule30.SparseTag.Posting
