import Rule30.CouplerEchoBoard
import Rule30.CopperGuardMeetRank

/-! The anchor's original address becomes the top input of the
gate. A full strip return brings the prepared contacts back intact. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)

variable (q : Loop.Setup) (a b : Bool)

theorem commute (x : Row) (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm

def unit : Clock where
  x := start q a b
  d := roof q
  P := 1
  E := 0
  B j := Copper.locate (start q a b) (roof q) (west q) (2^j)
  H i l := by
    rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,
      support q a b (i+1) (by omega),support q a b (i+1+1) (by omega)]
    simp [localRule]
  L j := by
    rw [Nat.one_mul]
    exact Copper.found (left q a b) (by rw [topPosition];unfold Equal.west;omega) (nonzero j)

theorem rankAt : (unit q a b).tap (rank q.k)=pin q := by
  have h := ref.change (rank q.k)
  rw [Clock.row,show ref.P=1 from rfl,Nat.one_mul] at h
  have r := GuardMeet.transfer h (exposed q a b)
  have f := ((unit q a b).change (rank q.k)).after (entry q)
  rw [Clock.row,show (unit q a b).P=1 from rfl,Nat.one_mul,commute] at f
  have z := f.unique r
  rw [place] at z
  omega

theorem returns (i : Int) (l : -268≤i) :
    run (start q a b) (Loop.span q) i=start q a b (i-↑(Loop.span q)) := by
  have u := ((unit q a b).change (rank q.k)).2
  rw [rankAt,Clock.row,show (unit q a b).P=1 from rfl,Nat.one_mul] at u
  have h : Returns (start q a b) (pin q+1) (2^rank q.k) := fun j g => u _ (by omega)
  have z := (h.deep 300).repeatAt q.w 0 (i-↑(Loop.span q)) (by rw [position];omega)
  rw [Nat.add_zero,Ruler.origin] at z
  change frame (start q a b) (Loop.span q) (i-↑(Loop.span q))=_ at z
  rw [frame,Int.sub_add_cancel] at z
  exact z

theorem idle : start q true true=standby q := by
  have f : ∀i, pin q-2≤i → standby q i=plate q.k true true (i+↑(Loop.span q)) := by
    intro i l
    have h := (unit q true true).change (rank q.k)
    rw [rankAt,Clock.row,show (unit q true true).P=1 from rfl,Nat.one_mul] at h
    have e := GuardMeet.transfer (y:=standby q) h (fun j k => (uniform q true true j k).symm)
    have r : Returns (standby q) (pin q+1) (2^rank q.k) := fun j g => e.2 _ (by omega)
    have z := (r.deep 300).repeatAt q.w 0 i (by omega)
    rw [Nat.add_zero,Ruler.origin] at z
    change frame (standby q) (Loop.span q) i=_ at z
    rw [frame,restored] at z
    exact z.symm
  have m := (ready true true q.k).contacts
  change plate q.k true true 31=true ∧ plate q.k true true 29=false at m
  funext i
  rw [start]
  split
  · subst i
    rw [f _ (by omega),position,Int.sub_add_cancel,m.1]
  split
  · subst i
    rw [f _ (by omega),show pin q-2+↑(Loop.span q)=29 by rw [position];omega,m.2]
    rfl
  rfl

theorem atContact (i : Int) (l : -268≤i) :
    run (start q a b) (Loop.span q) i=plate q.k a b i := by
  have m := (ready a b q.k).contacts
  change plate q.k a b 31=a ∧ plate q.k a b 29=(!b) at m
  rw [returns _ _ _ _ l,start,position]
  split
  · rw [show i=31 by omega,m.1]
  split
  · rw [show i=29 by omega,m.2]
  have u := returns q true true i l
  rw [idle,restored] at u
  rw [←u,plate,plate]
  by_cases h : i≤0
  · rw [if_pos (by omega),if_pos (by omega),lay,lay,if_pos h,if_pos h]
  by_cases d : 31<i
  · rw [if_neg (by omega),if_neg (by omega)]
  have z : ∀ a b : Bool, ∀ j : Fin 31, j.val≠28 → j.val≠30 →
      (Nand.key true true true).testBit j.val=(Nand.key true a b).testBit j.val :=
    by decide +kernel
  rw [if_pos (by omega),if_pos (by omega),lay,lay,if_neg h,if_neg h]
  exact z _ _ ⟨(i-0-1).toNat,by omega⟩ (by simp;omega) (by simp;omega)

theorem launched (u : Nat) (i : Int) (l : -268≤i-↑u) :
    run (start q a b) (Loop.span q+u) i=run (plate q.k a b) u i := by
  rw [run_add]
  exact light_cone fun j v _ => atContact q a b j (by omega)

end Rule30.Coupler.Echo
