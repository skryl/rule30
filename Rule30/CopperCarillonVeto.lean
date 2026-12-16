import Rule30.CopperCarillonReturn

/-! Replacing any one active return by a one-cell diagnostic toggle prevents the second watch of the corresponding trial. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

open Token HiddenTile.Holly.Home

def quiet (i : Nat) := if i%8=2 then hot else clear

def flip (x : Row) : Row := fun i => if i=2 then !x i else x i

theorem change {x : Row} {p : Program} {k : Nat} (h : Station x p k (datum (pair hot))) :
    Station (flip x) p k initial := by
  obtain ⟨u,v,w⟩ := Register.cells h.2
  have t : flip x=assign x 0 initial.a initial.b initial.c := by
    funext i
    by_cases m : i=0
    · subst i;rw [flip,if_neg (by decide),u];rfl
    by_cases n : i=1
    · subst i;rw [flip,if_neg (by decide),v];rfl
    by_cases l : i=2
    · subst i;rw [flip,if_pos rfl,w];rfl
    simp [flip,assign,m,n,l]
  rw [t]
  exact Station.replace h _

theorem carry (i : Nat) (b : Bool) (h : i%8=0 → b=false) :
    act i b (quiet i)=quiet (i+1) := by
  rw [quiet,quiet,act]
  obtain w|w|w|w|w|w|w|w : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨
      i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by omega
  · rw [h w,w,if_neg (by omega),if_neg (by omega)]
    rfl
  · rw [w,if_neg (by omega),if_pos (by omega)];rfl
  all_goals rw [w];simp only [show (i+1)%8≠2 by omega,if_neg];rfl

theorem muted (s : Stream) (k d : Nat) (p : k%8≠2)
    (a : ∀i,k≤i → i<k+d → i%8=0 → s i=false) :
    initial.history (program s) k d=datum (pair (quiet (k+d))) := by
  induction d with
  | zero => rw [Nat.add_zero,quiet,if_neg p];rfl
  | succ d ih =>
    rw [Register.history,ih (fun i h u => a i h (by omega)),program,translated,
      carry _ _ (a _ (by omega) (by omega)),Nat.add_assoc]

theorem consecutive {x : Row} {p : Program} {k : Nat} {r : Register}
    (h : Station x p k r) (d : Nat) (a : watch x (moment d)) :
    (r.history p k (d+1)).a=true := by
  have t (i : Nat) (b : i<4096) :
      Nine.beat (departure (p (k+d) (r.history p k d).tally)) i=Nine.beat 0 i := by
    have w := a i b
    rwa [moment,Nat.add_assoc,run_add,(h.each d).ready.hears i (by omega)] at w
  have z := watch.drop (u:=486) ((t _ (by decide)).trans (by decide))
    ((t _ (by decide)).trans (by decide))
  rw [Register.history]
  exact (departure.zero _).mp z.1

end Rule30.Copper.Carillon
