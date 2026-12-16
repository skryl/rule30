import Rule30.CopperChordLaunch

/-! Both source branches run forever. Only a high initial command produces the recurring 40-cycle. A single fixed detector distinguishes all ticks and a site-2 toggle exchanges the complete encodings. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false
open Track.Latch.Pair (payload)
variable (h : Nat)

theorem silent (j : Nat) : ¬Track.Triple (root h false) j := by
  by_cases a : j<6
  · intro g
    have t := g.1
    obtain rfl|rfl|rfl|rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    all_goals exact (show some false ≠ some true by decide) t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  rw [triple]
  exact Track.Latch.quiet payload _ (wide h) k

theorem recurring :
    ∃j,∀i,Track.Triple (root h true) (j+i) ↔ i%40=0 := by
  obtain ⟨k,e⟩ := narrow h
  let t := Weave.clock (Track.Latch.machine payload).compile (false,input h true) k
  have g : Carillon.Locked payload (input h true) t :=
    ((Track.Latch.machine payload).reached _ k).trans
      (congrArg (Weave.start (Track.Latch.machine payload).compile) e)
  refine ⟨6+t,fun i => ?_⟩
  rw [Nat.add_assoc,triple]
  constructor
  · intro f
    have v := Track.Triple.later g (Nat.le_add_right _ _) f
    rw [Nat.add_sub_cancel_left,Track.Latch.triple_iff] at v
    exact v
  intro f
  obtain ⟨l,rfl⟩ := Nat.dvd_of_mod_eq_zero f
  exact Track.Latch.sample _ (Carillon.shift g l)

theorem expected (b : Bool) : (∃j,Track.Triple (root h b) j) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨j,a⟩ => silent h j a) (by decide)
  obtain ⟨j,e⟩ := recurring h
  exact iff_of_true ⟨j,(e 0).mpr rfl⟩ rfl

def fixture : Head := ⟨source,List.replicate 5 false ++ Weave.input (block h)⟩
def board (b : Bool) := (fixture h).row key b

theorem duration (b : Bool) : (go h b).length=6+40*D h := by
  rw [go,List.length_cons,List.length_append,List.length_replicate,Weave.length,widthAt]
  omega

theorem live (b : Bool) (k : Nat) :
    Flare.Focus.Path.live source (go h b) k := fun i _ => nonempty h b i

theorem reports (b : Bool) (t : Nat) :
    report (board h b) t ↔ b=true ∧ ∃k,t=date key.polarity k :=
  timing b key.polarity (fixture h).east t

theorem exact (b : Bool) :
    (∃t,report (board h b) t) ↔ ∃j,Track.Triple (root h b) j := by
  rw [expected]
  exact ⟨fun ⟨_,a⟩ => ((reports _ _ _).mp a).1,
    fun a => ⟨_,(reports _ _ _).mpr ⟨a,0,rfl⟩⟩⟩

theorem veto (b : Bool) : Carillon.flip (board h b)=board h (!b) :=
  change key b (fixture h).east

end Rule30.Copper.Chord
