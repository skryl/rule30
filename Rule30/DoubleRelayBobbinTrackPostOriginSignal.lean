import Rule30.DoubleRelayBobbinTrackPostOriginRead

/-! A single prefix predicate for the fixed Script interpreter. No
instance, input length or appointment time is supplied to the predicate.
The alignment of the row transmits its length in the first arrival. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope.Origin
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open TrackUniform (pad pack)
open TrackOrigin (root tag)
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def signal (P : Word) (s : Nat → Bool) (n : Nat) :=
  let m := Odometer.first s n-164
  if lag P m+164≤n then
    let x := rewind s n
    Scope.signal P (extract P m x) (prior P m x) (n-lag P m)
  else false

def listen (P u : Word) := signal P (fun i=>u[i]?.getD false) (u.length-1)

def samples (x : Row) (n : Nat) : Word := List.ofFn fun i : Fin (n+1)=>trace x 0 i

variable {n : Nat} {s : Nat → Bool} (e : ∀i≤n,s i=trace (board h) 0 i)

include e in
theorem exact : signal P s n=true ↔
    ∃j,(log h j).receipt+lag P w.length=n ∧ Wheel.high h j := by
  rw [signal]
  dsimp only
  by_cases l : lag P w.length+164≤n
  · obtain ⟨r,f,b⟩ := identified h e l
    rw [r] at f b ⊢
    rw [if_pos l,f,Scope.exact h b]
    apply exists_congr
    intro j
    exact and_congr_left (fun _=>by omega)
  have early : ¬lag P (Odometer.first s n-164)+164≤n := by
    rw [count h e]
    unfold lag last at *
    by_cases z : n<164+w.length
    · omega
    rw [Nat.min_eq_right (by omega),Nat.add_sub_cancel_left]
    exact l
  rw [if_neg early]
  constructor
  · intro a;contradiction
  rintro ⟨j,g,_⟩
  have q := lead h j
  omega

theorem prefix_point (n : Nat) : listen P (samples (board h) n)=true ↔
    ∃j,(log h j).receipt+lag P w.length=n ∧ Wheel.high h j := by
  simp only [listen,samples,List.length_ofFn,Nat.add_sub_cancel]
  apply exact h
  intro i l
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),List.getElem_ofFn]
  rfl

theorem recurrent (cut : Nat) :
    (∃n≥cut,listen P (samples (board h) n)=true) ↔ H := by
  constructor
  · rintro ⟨n,_,a⟩
    obtain ⟨j,_,b⟩ := (prefix_point h n).mp a
    exact (Wheel.single h 0).mp ⟨j,Nat.zero_le _,b⟩
  intro g
  obtain ⟨j,f,b⟩ := (Wheel.single h cut).mpr g
  have q := lead h j
  exact ⟨(log h j).receipt+lag P w.length,by omega,(prefix_point h _).mpr ⟨j,rfl,b⟩⟩

namespace Script
open Latch.Script (word correct)

/-- A fixed decidable test on a nonempty column prefix. -/
def test := listen Latch.Script.P

theorem listens {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r)) (cut : Nat) :
    (∃n≥cut,test (samples (board (correct p s)) n)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := recurrent (correct p s) cut

end Script
end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope.Origin
