import Rule30.PentaTollEastStrikeGridFifoCadenceDwell

/-! No additional register field. At some arbitrarily late sample
the literal queue is low where each periodic reference would be high.
This gives a finite upper bound on the shared prefix. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (bank enlarge)
open Track.Latch.Fixed (alphabet word)
open Entry (pitch reference)
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

theorem edge {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (s : (enlarge a).B=2097152) (k m : Nat) :
    let v := Track.frame (bank a c) k m
    k+1<v.length ∧ v[k]?=some true ∧ v[k+1]?=some false := by
  have l := Startup.longEnough a c s
  have g (i : Nat) (h : i<2) :
      (Track.frame (bank a c) k m)[k+i]?=some (decide (i=0 ∨ i=8388608)) := by
    rw [Track.frame,List.append_assoc,List.getElem?_append_right (by rw [Track.Z_length];omega),
      Track.Z_length,Nat.add_sub_cancel_left,List.getElem?_append_left (by omega),
      Startup.pair _ _ s (by omega)]
  exact ⟨by rw [Track.frame,List.length_append,List.length_append,Track.Z_length];omega,
    g 0 (by decide),g 1 (by decide)⟩

theorem mixed : ∃k,k+1<pitch ∧ Entry.record[k]?=some true ∧ Entry.record[k+1]?=some false := by
  have h : Entry.record.length=pitch := Entry.recordSize
  rw [←h]
  unfold Entry.record Track.Alphabet.block
  exact ⟨_,edge _ _ TrackLyric.Sender.magnitude _ _⟩

theorem varied (d : Nat) (h : d=2 ∨ d=6) : Ring.varied (reference d) (11+d+2*pitch) := by
  intro b
  obtain ⟨k,l,q,r⟩ := mixed
  have v := b (11+d+2*pitch+k) (by omega)
  rw [Nat.add_assoc _ k 1,Entry.label d h 0 (k+1) l,Entry.label d h 0 k (by omega),q,r] at v
  exact Bool.false_ne_true v

def guide (d t : Nat) :=
  decide (t%7=5 ∧ (↑(11+d+2*pitch:Nat):Int)≤axis t) && Sync.trace (reference d) t
def horizon (t : Nat) := (Sync.site t).toNat+t

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def recording := Sync.trace (fixedBoard p s).x

theorem installed : initial gate (fixedBoard p s).x := by
  dsimp only [fixedBoard,board,image]
  exact seed fixed _

theorem diverge (d : Nat) (h : d=2 ∨ d=6) (cut : Nat) :
    ∃t,cut<t ∧ guide d t=true ∧ recording p s t=false := by
  let u := payload Track.Latch.Fixed.P (word p s)
  have e (i : Int) (l : (↑(8+u.length:Nat):Int)≤i) : (fixedBoard p s).x i=false := by
    dsimp only [fixedBoard,board,image]
    exact tail u _ (by omega)
  obtain ⟨t,c,o,r,a,b⟩ := Ring.distinct (Entry.periodic d h) (varied d h) (by decide) e cut
  exact ⟨t,c,by rw [guide,decide_eq_true ⟨o,r⟩,a];rfl,b⟩

theorem limit (t : Nat) (a : guide (Startup.pad p s) t=true) (b : recording p s t=false) :
    Entry.border p s≤horizon t := by
  apply Classical.byContradiction
  intro no
  have z : Sync.site t+(t:Int)<↑(Entry.border p s) := by unfold horizon at no;omega
  rw [guide,Bool.and_eq_true] at a
  have h : recording p s t=Sync.trace (reference (Startup.pad p s)) t := Entry.common _ _ t _ z
  rw [a.2,b] at h
  contradiction

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
