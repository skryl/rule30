import Rule30.DoubleRelayBobbinTrackRetryRace

/-! Two adjacent-pair races eliminate the spacing condition. Each
race stops on the first nonzero pair after arming. Empty makes both
pairs show 01. A live head makes at least one pair show 10 first. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

def first (q : Panel) (j : Nat) := (q.distance (j+1)+1)/2
def second (q : Panel) (j : Nat) := (q.distance (j+2)+1)/2

def approve (q : Panel) (j : Nat) (x : Row) (T : Nat) :=
  Winner x (q.source-↑(first q j)+↑T) true ∧
  Winner x (q.source-↑(second q j)+↑T) true

def reject (q : Panel) (j : Nat) (x : Row) (T : Nat) :=
  Winner x (q.source-↑(first q j)+↑T) false ∨
  Winner x (q.source-↑(second q j)+↑T) false

variable (q : Panel)

theorem negative {j T : Nat} {x : Row} (h : reject q j x T) : ¬approve q j x T := by
  intro g
  rcases h with h | h
  · exact exclusive h g.1
  exact exclusive h g.2

private theorem room (n r a : Nat) (l : a≤n) :
    let j := 3*n
    a+first q j<q.distance (j+1) ∧ a+second q j<q.distance (j+2) ∧
    a≤first q j ∧ a≤second q j ∧
    2*first q j+3<q.distance (j+3+(r+4)) ∧ 2*second q j+3<q.distance (j+3+(r+4)) := by
  intro j
  have e := distance q (j+1)
  have f : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  have g := Coupler.Surge.length q (j+2) (1+(r+4))
  rw [show j+2+(1+(r+4))=j+3+(r+4) by omega] at g
  have m : j=3*n := rfl
  unfold first second
  omega

theorem duel {n t : Nat} {x : Row} {w : Word} (h : Ruler.frame x t=q.deck (3*n) w)
    (r k a : Nat) (l : a≤n) :
    let T := origin q (3*n) (r+4) k t
    if w.isEmpty then approve q (3*n) (run x (T+a)) T
    else reject q (3*n) (run x (T+a)) T := by
  intro T
  obtain ⟨p,v,g,z,f,d⟩ := room q n r a l
  rw [run_add]
  have u : view (run x T) T=send q (3*n) (r+4) k (q.deck (3*n) w) := fired h _ _
  cases w with
  | nil =>
    change approve _ _ _ _
    rw [approve,←winner_view,←winner_view,u]
    exact ⟨right q (clear ..) f g,right q (clear ..) d z⟩
  | cons b w =>
    change reject _ _ _ _
    rw [reject,←winner_view,←winner_view,u]
    cases b
    · exact Or.inr (left_win q (low ..) v (by unfold second;omega))
    exact Or.inl (left_win q (high ..) p (by unfold first;omega))

theorem countermand {n t : Nat} {x : Row} (h : Ruler.frame x t=q.deck (3*n) [])
    (r k a l : Nat) (z : a≤n) (e : l≤k) :
    let T := origin q (3*n) (r+4) k t
    reject q (3*n) (run (changed q x (3*n) t l T) a) T := by
  intro T
  exact Or.inr (veto_race q h _ k l _ a e (room q n r a z).2.1 (by unfold second;omega))


theorem dual_exact {n t : Nat} {x : Row} {w : Word} (h : Ruler.frame x t=q.deck (3*n) w)
    (r k a : Nat) (l : a≤n) :
    let T := origin q (3*n) (r+4) k t
    approve q (3*n) (run x (T+a)) T ↔ w=[] := by
  cases w with
  | nil => exact iff_of_true (duel q h r k a l) rfl
  | cons b w => exact iff_of_false (negative q (duel q h r k a l)) (by simp)

def bothRight (s : Reader.Plans) (size d : Nat) (x : Row) (n r k a : Nat) :=
  let q := Queue.board d x
  ∃t L, Open s size d x n t L ∧
    let T := origin q (3*n) (r+4) (L+1+k) t
    approve q (3*n) (run x (T+min a n)) T

theorem both_right (s : Reader.Plans) (p : CTS.Program) (w : Word) (n r k a : Nat) :
    bothRight s p.size (Queue.data p).length ((Queue.code p).row w) n r k a ↔
      CTS.halted (iterateSource CTS.next (CTS.initial p w) n) := by
  simp only [bothRight,(Queue.fixedClock (Queue.ready p w)).1,opened,
    and_assoc,exists_and_left,exists_eq_left]
  exact dual_exact _ (arrival p w n) r _ _ (Nat.min_le_right ..)

theorem universal_duel {m : Nat} (s : Reader.Plans) (prog : Fin m → Two.Instr (Fin m))
    (z : Two.Config (Fin m)) (r k a : Nat → Nat)
    (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃i,cut≤i ∧ service i ∧ bothRight s 8 (Queue.data Fixed.source).length
       (Fixed.encoding.row (Fixed.input prog z)) i (r i) (k i) (a i)) ↔
      Halts (Two.step prog) (Two.stopped prog) z := by
  have g := Reader.arbitrary_omissions s Fixed.source (Fixed.input prog z) service live cut
  have f (i : Nat) := both_right s Fixed.source (Fixed.input prog z) i (r i) (k i) (a i)
  change (∃i,cut≤i ∧ service i ∧ bothRight s Fixed.source.size (Queue.data Fixed.source).length
       ((Queue.code Fixed.source).row (Fixed.input prog z)) i (r i) (k i) (a i)) ↔ _
  simp only [f]
  simpa only [Reader.exact_answer] using g.trans (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
