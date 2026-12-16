import Rule30.TrackLyricGrid
import Rule30.Locality

/-! The literal Latch.Fixed input has a universal initial segment. No
counter, table or arbitrary finite suffix can alter the raw pickup pair
in the first 21 slots, including both armed slots 5 and 19. -/
namespace Rule30.TrackLyric.Sender
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East
open DoubleRelay.Bobbin
open Track.Latch hiding input
open scoped List
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 1500

theorem agreeEast {u v a b : Word} {x y : Row} (h : u <+: v)
    (l : East x u a) (r : East y v b) (j : Int)
    (f : 8≤j) (e : j<12+2*(u.length:Int)) : x j=y j := by
  have z := h.length_le
  rw [atSite l j f,atSite r j f]
  unfold cell
  split
  · rfl
  rw [if_pos (by omega : (j-8).toNat≤4+2*u.length),
      if_pos (by omega : (j-8).toNat≤4+2*v.length)]
  unfold TrackDuet.pad
  rw [if_neg (by omega : (j-8).toNat-4≠2*u.length),
      if_neg (by omega : (j-8).toNat-4≠2*v.length)]
  obtain ⟨t,rfl⟩ := h
  rw [List.getElem?_append_left (by omega)]

theorem common {u v : Word} (h : u <+: v) (a b : Word → Word)
    (j : Int) (e : j<12+2*(u.length:Int)) :
    (install a).row u j=(install b).row v j := by
  by_cases f : j<8
  · rw [rowEq,rowEq]
    rw [StrikeGrid.lyric,StrikeGrid.Filter.built StrikeGrid.periodic,
      StrikeGrid.Filter.built StrikeGrid.periodic,
      StrikeGrid.Filter.row_eq,StrikeGrid.Filter.row_eq,if_pos f,if_pos f]
  exact agreeEast h (mounted a u) (mounted b v) j (by omega) e

theorem contactPair {u v : Word} (h : u <+: v) (a b : Word → Word)
    (k : Nat) (l : 524288*k+69281<12+2*u.length) :
    run ((install a).row u) (524288*k+69108) 168=
      run ((install b).row v) (524288*k+69108) 168 ∧
    run ((install a).row u) (524288*k+69116) 165=
      run ((install b).row v) (524288*k+69116) 165 := by
  constructor <;> apply light_cone <;> intro j _ _ <;>
    exact common h a b j (by omega)

theorem blind {u v : Word} (h : u <+: v) (a b : Word → Word)
    (k : Nat) (l : 524288*k+69281<12+2*u.length) :
    pickup ((install a).row u) k ↔ pickup ((install b).row v) k := by
  obtain ⟨e,f⟩ := contactPair h a b k l
  rw [pickup,pickup,e,f]

theorem mapPrefix {u v : Word} (h : u <+: v) : Weave.input u <+: Weave.input v := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨Weave.input w,(List.flatMap_append ..).symm⟩

def zeroTape (n : Nat) := Weave.input (Track.Z n)

theorem zeros (n : Nat) : (zeroTape n).length=8*n := by
  rw [zeroTape,Weave.length,Track.Z_length]

theorem leading (p : Two.CM.Table) (s : Two.CM.State) {n : Nat} (h : n≤672987) :
    zeroTape n <+: input p s := by
  have r : n≤Track.Latch.port Fixed.alphabet false := by
    rw [Track.Latch.port,Fixed.alphabet,(Weave.Counter.Small.full _).1,Universal.size_eq]
    exact h
  have g : Track.Z n <+: Fixed.word (Two.CM.program p) (Two.CM.start p s) := by
    unfold Fixed.word Track.Latch.input Track.Latch.framed Track.Latch.panel
      Track.Latch.headBlock
    exact ((Track.frame_left _ r).trans (List.prefix_append _ _)).trans
      (List.prefix_append _ _)
  exact mapPrefix g

def reference (n : Nat) := (install (fun _ => [])).row (zeroTape n)

theorem shared (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (n k : Nat) (h : n≤672987) (l : 524288*k+69281<12+16*n) :
    pickup (reference n) k ↔ pickup ((install aux).row (input p s)) k :=
  blind (leading p s h) _ aux k (by rw [zeros];omega)

theorem quiet (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    {keep : Nat → Bool} {delay : Nat → Nat}
    (w : Traffic Fixed.program ((install aux).row (input p s))
      (input p s).length (aux (input p s)).length keep delay)
    (n k : Nat) (h : n≤672987) (l : 524288*k+69281<12+16*n) (phase : k%14=5) :
    ¬pickup (reference n) k := by
  intro z
  obtain ⟨i,_,g⟩ := w.1 k phase ((shared p s aux n k h l).mp z)
  have q : TrackDuet.Ongoing Fixed.program (input p s) :=
    (Fixed.correct (Two.CM.program p) (Two.CM.start p s)).ongoing
  have y := deliveryBound q aux delay i
  have t := (leading p s h).length_le
  rw [zeros] at t
  omega

end Rule30.TrackLyric.Sender
