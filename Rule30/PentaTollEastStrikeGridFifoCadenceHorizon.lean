import Rule30.PentaTollEastStrikeGridFifoCadenceEntry

/-! Each actual compiled input has a large spacetime region shared
with both terminating and nonterminating inputs. The comparison
matches the padding bit for bit and applies to any observation path. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open TrackLyric.Half (stem)
open Track.Latch (Fixed.word)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

def head (u : Word) (d : Nat) := [true,false]++Track.Z d++(true::u)

theorem headLength (u : Word) (d : Nat) : (head u d).length=3+d+u.length := by
  simp only [head,List.length_append,List.length_cons,List.length_nil,Track.Z_length]
  omega

theorem headPrefix {u v : Word} (P : Word) (l : u <+: v) :
    head u (TrackUniform.pad v) <+: payload P v := by
  rw [literal]
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  rw [head,TrackUniform.pack,List.append_assoc]
  apply (List.prefix_append_right_inj _).mpr
  apply (List.prefix_append_right_inj (Track.Z _)).mpr
  exact (List.prefix_append_right_inj ([true] : Word)).mpr l

theorem agree (u v w : Word) (a : u <+: v) (b : u <+: w)
    (i : Int) (l : i<8+(u.length:Int)) :
    (install gate 0 7).row v i=(install gate 0 7).row w i := by
  rw [built fixed,built fixed,Controller.row,Controller.row]
  split
  · rfl
  split
  · rfl
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  have h : (i-8).toNat<u.length := by omega
  rw [List.getElem?_append_left h,List.getElem?_append_left h]

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def border := 11+Startup.pad p s+(stem (2^rank p s)).length
def matchCone (x y : Row) (b : Nat) := ∀t : Nat,∀i : Int,i+t<(b:Int) → run x t i=run y t i

theorem width :
    border p s=11+Startup.pad p s+(2^rank p s+1)*3518437343100928 := by
  rw [border,TrackLyric.Half.span,TrackLyric.Half.base,Startup.exactStride]

theorem replica (q : Fin 2 → Two.Instr (Fin 2)) (limit : Nat) :
    ∃u : Two.Config (Fin 2),limit≤rank q u ∧ Startup.pad p s=Startup.pad q u ∧
      matchCone (Probe.fixedBoard p s).x (Probe.fixedBoard q u).x (border p s) := by
  obtain ⟨u,e,g⟩ := realize q (limit+rank p s) _ (Startup.either p s)
  refine ⟨u,by omega,e.symm,?_⟩
  have a := headPrefix Track.Latch.Fixed.P (shared p s _ (Nat.two_pow_pos _) (Nat.le_refl _))
  have b := headPrefix Track.Latch.Fixed.P (shared q u _ (Nat.two_pow_pos (rank p s))
    (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show TrackUniform.pad (Track.Latch.Fixed.word q u)=Startup.pad p s from e] at b
  intro t i h
  apply light_cone
  intro j _ l
  dsimp only [Probe.fixedBoard,board,image]
  apply agree (head (stem (2^rank p s)) (Startup.pad p s)) _ _ a b j
  rw [headLength]
  unfold border at h
  omega

def loop : Fin 2 → Two.Instr (Fin 2) := fun _ => .incX 0
def stop : Fin 2 → Two.Instr (Fin 2) := fun _ => .halt

theorem divergent (u : Two.Config (Fin 2)) : ¬Halts (Two.step loop) (Two.stopped loop) u := by
  rintro ⟨_,h⟩
  exact Two.Instr.noConfusion h

theorem halted (u : Two.Config (Fin 2)) : Halts (Two.step stop) (Two.stopped stop) u := ⟨0,rfl⟩

theorem copies (limit : Nat) :
    ∃u v : Two.Config (Fin 2),limit≤rank loop u ∧ limit≤rank stop v ∧
      ¬Halts (Two.step loop) (Two.stopped loop) u ∧ Halts (Two.step stop) (Two.stopped stop) v ∧
      matchCone (Probe.fixedBoard p s).x (Probe.fixedBoard loop u).x (border p s) ∧
      matchCone (Probe.fixedBoard p s).x (Probe.fixedBoard stop v).x (border p s) := by
  obtain ⟨u,a,_,b⟩ := replica p s loop limit
  obtain ⟨v,c,_,d⟩ := replica p s stop limit
  exact ⟨u,v,a,c,divergent u,halted v,b,d⟩

/-- Even soundness restricted to the two-label loop forces a
lower bound on the first possible report on every input. -/
theorem detector (d : Detector)
    (sound : ∀u, d.eventually (Probe.fixedBoard loop u).x → Halts (Two.step loop) (Two.stopped loop) u)
    (t : Nat) (h : d.fires (run (Probe.fixedBoard p s).x t)) :
    (border p s:Int)<d.start+d.pattern.length+t := by
  obtain ⟨u,_,_,a⟩ := replica p s loop 0
  apply Int.lt_of_not_ge
  intro l
  apply divergent u
  apply sound
  refine ⟨t,?_⟩
  intro j
  rw [←a t _ (by omega)]
  exact h j

/-- This covers an arbitrary schedule of individual physical reads.
The path and acceptance rule must be common to all inputs. -/
theorem path (site : Nat → Int) (accept : Nat → Bool → Prop)
    (sound : ∀u t,accept t (run (Probe.fixedBoard loop u).x t (site t)) →
      Halts (Two.step loop) (Two.stopped loop) u)
    (t : Nat) (h : accept t (run (Probe.fixedBoard p s).x t (site t))) :
    (border p s:Int)≤site t+t := by
  obtain ⟨u,_,_,a⟩ := replica p s loop 0
  apply Int.le_of_not_gt
  intro l
  rw [a t _ l] at h
  exact divergent u (sound u t h)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
