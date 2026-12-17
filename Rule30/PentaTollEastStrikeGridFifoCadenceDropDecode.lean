import Rule30.PentaTollEastStrikeGridFifoCadenceDropReceipt

/-! A one-cell causal late reader for the universal queue. No cutoff,
program, width or initial counter is supplied. The second compilation
makes the initial counter recoverable from the physical placement.
Only a bounded part of the initial orbit is synthesized. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1600

def attempt (r cut d : Nat) (v : Word) :=
  (List.range v.length).any fun u =>
    decide (atBlock r u=d) && (List.range v.length).any fun i =>
      test (installAt r u) (settings (original u)) d cut v i

def read (r : Nat) := observe (attempt r)
def recording (r u : Nat) := trace (installAt r u)
def stops (u : Nat) := Halts (Two.step Universal.program) (Two.stopped Universal.program) (reg u)

variable (r u : Nat) (a : 0<r) (cut : Nat)
include a

/-- Choosing r divisible by the fixed western period preserves even
the phase at globally aligned sites. -/
theorem fixedWest (v : Word) (i : Int) (h : (install gate 0 7).left.bits.length ∣ r)
    (l : i+↑(8*atBlock r u:Nat)<(install gate 0 7).start v) :
    installAt r u i=(install gate 0 7).row v i := by
  let w := Glide.contents Universal.program (reg u)
  have e : (original u).x=(install gate 0 7).row w := by
    dsimp only [original,Probe.fixedBoard,board,image,w,Glide.contents]
  have s : (install gate 0 7).start w=(install gate 0 7).start v := by
    dsimp only [install,Controller.install,Diagonal.Packets.Spatial.encode]
  have m : (install gate 0 7).left.bits.length ∣ 8*atBlock r u := by
    rw [atBlock,←Nat.mul_assoc,Nat.mul_comm 8,Nat.mul_assoc]
    exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
  rw [placed r u a,e]
  exact Glide.phase _ w v _ m s i (by rw [s];exact l)

theorem receipt (n : Nat) (h : read r (segment (recording r u) cut n)=true) :
    ∃i,Quarter.high (original u) i ∧
      tick (original u) (atBlock r u) i 1≠tick (original u) (atBlock r u) i 26 ∧
      High (original u) (atBlock r u) cut (segment (recording r u) cut n) i 1 ∧
      High (original u) (atBlock r u) cut (segment (recording r u) cut n) i 26 := by
  have b := valid (station r u a) (attempt r) cut n h
  simp only [attempt,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨v,_,e,i,_,t⟩ := b
  have z := injective r a e
  subst v
  have w : (original u).d=8 := by dsimp only [original,Probe.fixedBoard,board]
  exact ⟨i,actualPair (original u) (placed r u a) (clear (station r u a)) w _ _ _ t⟩

theorem sound (n : Nat) (h : read r (segment (recording r u) cut n)=true) : stops u := by
  obtain ⟨_,e,_⟩ := receipt r u a cut n h
  exact Quarter.sound (original u) (Track.Latch.Fixed.correct Universal.program (reg u)) e

theorem eventualReport (h : stops u) :
    ∃k,∀n,k≤n → read r (segment (recording r u) cut n)=true := by
  apply sufficient (station r u a) (attempt r) cut
  obtain ⟨i,b,t⟩ := (Quarter.detection (original u)
    (Track.Latch.Fixed.correct Universal.program (reg u)) (cut.log2+8)).mpr h
  obtain ⟨k,f⟩ := complete (placed r u a) (clear (station r u a)) _ cut i b
    ((Reader.accepts _ i).mpr t)
  refine ⟨k+i+u+1,?_⟩
  intro n l
  simp only [attempt,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,segmentLength]
  exact ⟨u,by omega,rfl,i,by omega,f n (by omega)⟩

omit a in
theorem physicalPath (t : Nat) :
    recording r u t=run (installAt r u) t (site t) := raw _ _

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def machine := installAt r (Universal.number p s)

/-- The same physical trajectory carries the ordinary eight-phase
queue and the timing words. There are no edits after startup. -/
theorem orbit (t : Nat) (i : Int) :
    run (machine r p s) t i=
      run (Probe.fixedBoard Universal.program (Universal.initial p s)).x t
        (i+↑(8*atBlock r (Universal.number p s):Nat)) := by
  rw [machine,placed r _ a,Glide.moved]
  dsimp only [original,reg,Universal.initial]

theorem persistent (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀n,k≤n → read r (segment (fun t => run (machine r p s) t (site t)) cut n)=true := by
  have e := eventualReport r (Universal.number p s) a cut ((Universal.fixed p s).mpr h)
  have z : (fun t => run (machine r p s) t (site t))=recording r (Universal.number p s) :=
    funext fun _ => (physicalPath _ _ _).symm
  rwa [z]

theorem detects :
    (∃n,read r (segment (fun t => run (machine r p s) t (site t)) cut n)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨n,b⟩
    have z : (fun t => run (machine r p s) t (site t))=recording r (Universal.number p s) :=
      funext fun _ => (physicalPath _ _ _).symm
    rw [z] at b
    exact (Universal.fixed p s).mp (sound r _ a cut n b)
  intro b
  obtain ⟨k,f⟩ := persistent r a cut p s b
  exact ⟨k,f k (Nat.le_refl _)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
