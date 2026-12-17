import Rule30.GridDelayOngoing

/-!
All inputs share a prescribed moving observation. The step after a
zero balance writes a physical high. At every earlier tick the chosen
site is low, and on increasing runs it stays low forever.
-/
namespace Rule30.Grid.DelayWord.Drift
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

theorem idle_pair (x : Word) (k t : Nat) (h : t<arrival x k) :
    HiddenTile.Strip (frame (row x) t) (ray k) 2 (pair (17+t)) := by
  have a := (complete x k).idle ((exterior x _).2 (Int.le_refl _)) h
  obtain ⟨w,p,_⟩ := placeAt x k
  rw [w,pair,show (17+offset (program (visit x k))+t)%34=(17+t)%34 by omega] at a
  exact a

theorem field_at (x : Word) (k t : Nat) (h : t≤arrival x k) :
    HiddenTile.Strip (frame (row x) t) (ray k-1242) 1242 (field Block.turn (17+t)) := by
  have b := suffix (next x k).1
  obtain ⟨w,p,_⟩ := placeAt x k
  rw [w] at b
  have z : Cold (row x) (ray k) 17 (program lap) := b.adjust (by omega)
  have a := z.wait (t:=t) fun r hr => idle_pair x k r (Nat.lt_of_lt_of_le hr h)
  rw [show program lap=Block.turn::program (tests true 7++tests false 5++[none]) from rfl,
    Cold] at a
  exact a.1

theorem left (x : Word) (k : Nat) (h : clock k≤arrival x k) :
    frame (row x) (clock k) (ray k-1)=true := by
  have z := field_at x k _ h 1241 (by decide)
  rw [show ray k-1242+↑(1241:Nat)=ray k-1 by omega,field,
    show (17+clock k)%34=28 by unfold clock;omega] at z
  exact z.trans (show (wall Block.turn 28).testBit 1241=true by decide +kernel)

theorem at_clock (x : Word) (k : Nat) :
    run (row x) (clock k+1) (site k)=localRule
      (frame (row x) (clock k) (ray k-1)) (frame (row x) (clock k) (ray k))
      (frame (row x) (clock k) (ray k+1)) := by
  rw [run,step,frame,frame,frame]
  unfold site clock ray
  congr 2 <;> omega

theorem quiet (x : Word) (k : Nat) (h : clock k<arrival x k) :
    run (row x) (clock k+1) (site k)=false := by
  have a := idle_pair x k _ h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,pair,
    show (17+clock k)%34=28 by unfold clock;omega] at a
  rw [at_clock,left x k (Nat.le_of_lt h),a]
  rfl

theorem positive_gate (x : Word) (h : direction x=true) :
    run (row x) (clock (seed x)+1) (site (seed x))=true := by
  have e : arrival x (seed x)=clock (seed x) := by
    rw [(backward x h _).2,clock];omega
  have u := (hot x (seed x)).2
  rw [h,e] at u
  have a := u 0 (by decide)
  have b := u 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  rw [Int.natCast_one] at b
  rw [at_clock,left x _ (Nat.le_of_eq e.symm),a,b]
  rfl

/-- Nearest zero among the first five cells of the waiting turn,
measured from its upper edge. -/
def skip (p : Nat) : Nat :=
  [4,1,1,3,2,1,1,2,1,2,1,2,1,1,5,1,3,1,2,1,1,1,4,1,2,1,1,2,3,1,1,1,2,1][p%34]?.getD 1

set_option maxHeartbeats 2000000 in
private theorem checked : ∀ p : Fin 34, 1≤skip p.val ∧ skip p.val≤5 ∧
    (wall Block.turn p.val).testBit (1242-skip p.val)=false := by
  decide +kernel

theorem low (x : Word) (k t : Nat) (h : t≤arrival x k) :
    frame (row x) t (ray k-↑(skip (17+t)))=false := by
  have a := checked ⟨(17+t)%34,by omega⟩
  dsimp only at a
  rw [show skip ((17+t)%34)=skip (17+t) by simp [skip]] at a
  rw [show ray k-↑(skip (17+t))=ray k-1242+↑(1242-skip (17+t):Nat) by omega,
    field_at x k t h _ (by omega),field]
  exact a.2.2

def slot (t : Nat) := 1+(t-727)/37740
def track (t : Nat) : Int :=
  if t=clock (slot t)+1 then site (slot t)
  else ray (slot t)-↑(skip (17+t))+↑t

theorem aligned (k : Nat) (h : 0<k) :
    track (clock k+1)=site k := by
  rw [track,show slot (clock k+1)=k by unfold slot clock;omega,if_pos rfl]

theorem silent (x : Word) (t : Nat) (h : direction x=true → t<clock (seed x)+1) :
    run (row x) t (track t)=false := by
  have z : t≤clock (slot t)+1 := by unfold clock slot;omega
  have a : t≤arrival x (slot t) ∧
      (t=clock (slot t)+1 → clock (slot t)<arrival x (slot t)) := by
    cases e : direction x
    · rw [(forward x e _).2]
      unfold clock slot at *
      omega
    have l := h e
    rw [(backward x e _).2]
    unfold clock slot at *
    have b := positive x e
    omega
  rw [track]
  split
  · next e =>
    have b := quiet x (slot t) (a.2 e)
    rw [←e] at b
    exact b
  exact low x (slot t) t a.1

theorem first (x : Word) (h : direction x=true) :
    let t := clock (seed x)+1
    (∀ r<t,run (row x) r (track r)=false) ∧ run (row x) t (track t)=true := by
  exact ⟨fun r hr => silent x r (fun _ => hr),by
    rw [aligned _ (positive x h),positive_gate x h]⟩

theorem detects (x : Word) :
    (∃ t, run (row x) t (track t)=true) ↔ direction x=true := by
  constructor
  · rintro ⟨t,h⟩
    cases e : direction x
    · rw [silent x t (by simp [e])] at h
      contradiction
    rfl
  intro h
  exact ⟨_,(first x h).2⟩

end Rule30.Grid.DelayWord.Drift
