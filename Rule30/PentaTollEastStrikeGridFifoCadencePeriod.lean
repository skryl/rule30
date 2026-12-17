import Rule30.PentaTollEastStrikeGridFifoCadenceLimit

/-! The two necessary silence tests are actual Rule 30 orbits. Their
eastern tails consist of one repeated finite record. No program counter
or history appears in the test on either one. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open TrackLyric.Half (plain stem)
open Track.Latch (enlarge bank)
open Track.Latch.Fixed (alphabet)
open Weave.Counter.Small (shrink)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

def record := (enlarge alphabet).block Track.Latch.Fixed.controller
  (bank alphabet Track.Latch.Fixed.controller) (.cell false (shrink (plain 1)))

theorem recordNext (m : Nat) : stem (m+1+1)=stem (m+1)++record := by
  have grow : TrackLyric.Half.initial (m+1+1)=TrackLyric.Half.initial (m+1)++[shrink (plain 1)] := by
    rw [TrackLyric.Half.initial,Weave.Index.array_succ,List.map_append]
    have t : plain (m+1)=plain 1 := by simp [plain]
    rw [t,List.map_cons,List.map_nil];rfl
  have changeBlock {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (w : List α)
      (l : 0<w.length) (z : α) :
      TrackLyric.Half.front a c (w++[z])=TrackLyric.Half.front a c w++
        (enlarge a).block c (bank a c) (.cell false z) := by
    cases w with
    | nil => contradiction
    | cons b w =>
      simp only [TrackLyric.Half.front,List.cons_append,Track.mark,List.map_append,List.map_cons,List.map_nil,
        Track.Latch.body,Track.Alphabet.tape_cons,Track.Alphabet.tape_append,List.append_assoc]
      simp only [Track.Alphabet.tape,List.flatMap_nil,List.append_nil]
  rw [stem,stem,grow]
  exact changeBlock _ _ _ (by rw [TrackLyric.Half.initial,List.length_map,Weave.Index.array_length];omega) _

theorem recordSize : record.length=3518437343100928 := by
  have h := congrArg List.length (recordNext 0)
  rw [List.length_append,TrackLyric.Half.span,TrackLyric.Half.span,
    TrackLyric.Half.base,Startup.exactStride] at h
  omega

def pitch : Nat := 3518437343100928

theorem prior (d m : Nat) :
    8+(head (stem (m+1)) d).length=11+d+(m+2)*pitch := by
  rw [headLength,TrackLyric.Half.span,TrackLyric.Half.base,Startup.exactStride]
  unfold pitch
  omega

theorem within (w v r : Word) (k j : Nat) (l : k<r.length)
    (h : j=8+w.length+k) : (install gate 0 7).row (w++r++v) j=r[k]?.getD false := by
  rw [east fixed _ _ (by omega),List.append_assoc,List.getElem?_append_right (by omega),
    show ((j:Int)-8).toNat-w.length=k by omega,List.getElem?_append_left l]

theorem label (d : Nat) (h : d=2 ∨ d=6) (m k : Nat) (l : k<pitch) :
    reference d (↑(11+d+(m+2)*pitch+k : Nat))=record[k]?.getD false := by
  let j := 11+d+(m+2)*pitch+k
  obtain ⟨u,e,a,g⟩ := extend loop d h (j+m+2)
  have b : m+1+1≤2^rank loop u := by
    have : rank loop u<2^rank loop u := Nat.lt_two_pow_self
    omega
  have z := headPrefix Track.Latch.Fixed.P (shared loop u (m+1+1) (by omega) b)
  rw [show TrackUniform.pad (Track.Latch.Fixed.word loop u)=d from e,recordNext] at z
  have push (w v : Word) : head (w++v) d=head w d++v := by
    simp only [head,List.append_assoc,List.cons_append]
  rw [push] at z
  obtain ⟨v,bv⟩ := z
  change reference d j=_
  have t : (Probe.fixedBoard loop u).x j=reference d j := g 0 j (by omega)
  rw [←t]
  dsimp only [Probe.fixedBoard,board,image]
  rw [←bv]
  apply within
  · rw [recordSize];exact l
  rw [prior]

theorem periodic (d : Nat) (h : d=2 ∨ d=6) (j : Nat) (l : 11+d+2*pitch≤j) :
    reference d (↑(j+pitch:Nat))=reference d j := by
  let z := j-(11+d+2*pitch)
  let m := z/pitch
  let k := z%pitch
  have b : k<pitch := Nat.mod_lt _ (by decide)
  have y : j=11+d+(m+2)*pitch+k := by
    have e := Nat.div_add_mod z pitch
    rw [Nat.mul_comm] at e
    change z/pitch*pitch+z%pitch=z at e
    rw [Nat.add_mul]
    unfold m k
    unfold z at *
    omega
  rw [show j+pitch=11+d+(m+1+2)*pitch+k by rw [Nat.add_mul,Nat.add_mul m] at *;omega,
    label d h _ _ b,y,label d h _ _ b]

theorem mounted (d : Nat) :
    Cadence.initial gate (reference d) := by
  constructor
  · intro j l
    exact (seed fixed (head (stem (j.toNat+1)) d)).base j l
  intro k l
  exact (seed fixed (head (stem ((0+(k:Int)).toNat+1)) d)).data k l

theorem tests :
    silent ↔ ¬Plate.alarm.eventually (reference 2) ∧ ¬Plate.alarm.eventually (reference 6) := by
  have test (d : Nat) : (¬Plate.alarm.eventually (reference d)) ↔
      ∀k,k%14=5 → pickup (reference d) k=false := by
    rw [Detector.eventually,show (∃t,Plate.alarm.fires (run (reference d) t)) ↔
      (∃t,0≤t ∧ Plate.alarm.fires (run (reference d) t)) by simp,selected (mounted d)]
    simp
  rw [test,test]
  exact ⟨fun s => ⟨s 2 (.inl rfl),s 6 (.inr rfl)⟩,by rintro ⟨a,b⟩ _ (rfl|rfl);exact a;exact b⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
