import Rule30.CopperGuardTwoSim

/-!
In normalized physical coordinates one ray carries a generated bit
to a sender at a common tick and site for a whole input width.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Ruler (frame)
open Queue.Tower.Sentry.Canal.Repetition (Failed)

def time (m : Nat) := Copper.raw prog (date m)
def ray (m : Nat) : Int := 40*↑(time m)+72
def offset (m : Nat) := site (slot m) (date m)

theorem position (m : Nat) : offset m+ray m=q.tap (slot m) := by
  unfold offset site ray time Copper.arrival Copper.port q
  omega

theorem same (w : Word) (t : Nat) :
    frame (encoding.row w) t (ray w.length)=frame (input w) t (q.tap (slot w.length)) := by
  rw [installed,start,row,frame,Copper.translate,←Int.add_assoc]
  rw [show site (slot w.length) (date w.length)+ray w.length=q.tap (slot w.length) from
    position _]
  rfl

theorem raw (w : Word) :
    run (encoding.row w) (time w.length) (ray w.length+↑(time w.length))=vote w := by
  apply Eq.trans (same w _)
  exact (retained _ _ _ _ _ (Int.le_refl _)).trans (capture w)

theorem generatedInput (w : Word) :
    let j := head (span w.length)
    let k := slot w.length
    let x := encoding.row w
    ∃ a, Reached (device w) (payload w) a ∧
      frame x (q.P*(a+2^j)) (ray w.length)=(!vote w) ∧
      frame x (q.P*(a+2^j+2^k)) (ray w.length)=vote w ∧
      q.P*(a+2^j+2^k)≤time w.length ∧
      frame x (time w.length) (ray w.length)=vote w := by
  obtain ⟨a,h,_,r,f⟩ := read (payload w) (date w.length)
  rw [sizePayload] at h
  rw [sizePayload,show vote (payload w)=vote w by simp [vote,present]] at r f
  have b := h.2.2.2
  rw [sizePayload] at b
  refine ⟨a,h,(same w _).trans r,(same w _).trans f,Nat.mul_le_mul_left _ ?_,raw w⟩
  change _≤beginAt (span w.length)+(options w.length).offset
  exact Nat.le_trans (Nat.add_le_add_right b _) (Nat.le_add_right ..)

theorem switch (w : Word) (t : Nat) (l : t≤time w.length) :
    let x := encoding.row w
    let T := time w.length
    let r := ray w.length
    altered x t r T (r+↑T)=(!vote w) ∧ ∀ i>r+↑T, altered x t r T i=run x T i := by
  have h := along (encoding.row w) _ (ray w.length) _ l
  exact ⟨(Bool.eq_not_of_ne h.1).trans (congrArg Bool.not (raw w)),h.2⟩

theorem diagnostic (w : Word) :
    Failed (altered (encoding.row w) (time w.length) (ray w.length)) 0 ↔ true∈w := by
  let m := w.length
  let T := time m
  let s := offset m
  let r := q.tap (slot m)
  have g : encoding.row w=Copper.place (input w) s := installed w
  have e : Copper.flip (run (encoding.row w) T) (ray m+↑T)=
      Copper.place (Copper.flip (run (input w) T) (r+↑T)) s := by
    funext i
    rw [g,Copper.flip,Copper.translate]
    change _=Copper.flip (run (input w) T) (r+↑T) (s+i)
    rw [Copper.flip]
    have z : s+ray m=r := position _
    split <;> split <;> first | rfl | omega
  have f (t : Nat) : altered (encoding.row w) T (ray m) t 0=altered (input w) T r t s := by
    rw [altered,altered]
    split
    · rw [g,Copper.translate,Int.add_zero]
    rw [e,Copper.translate,Int.add_zero]
  have v : Failed (altered (encoding.row w) T (ray m)) 0 ↔
      Failed (altered (input w) T r) s := by simp only [Failed,f]
  apply v.trans
  apply (veto (slot m) (date m) (data (payload w))).trans
  rw [show row (slot m) (date m) (data (payload w))=encoding.row w from (installed w).symm,
    (decision w).2.1,(decision w).1,draining]
  simp

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
