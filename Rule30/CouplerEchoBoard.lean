import Rule30.CouplerEchoGenerated
import Rule30.CopperDuoResult

/-! Keep the reference unshifted and use a phase-two plate. No
search for an accommodating eastern continuation is necessary. -/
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

def plate (k : Nat) (a b : Bool) : Row := fun i =>
  if i≤31 then lay 0 2 (Nand.key true a b) i else run anchor (delay k) i

def standby := Queue.Tower.Sentry.Canal.Edge.rewind (plate q.k true true) (↑(delay q.k)) (Loop.span q)

def start : Row := fun i =>
  if i=pin q then a else if i=pin q-2 then !b else standby q i

def entry := Loop.span q-delay q.k

theorem sum : entry q+delay q.k=Loop.span q := Nat.sub_add_cancel (Equal.plenty q)

theorem summit : roof q= -↑(entry q) := by
  have u := sum q
  rw [topPosition];omega

theorem place : ref.tap (rank q.k)=pin q+↑(entry q) := by
  have u := sum q
  unfold delay at u
  rw [position,offset];omega

theorem ready (k : Nat) : Nand.Gate (plate k a b) 0 true a b := by
  constructor
  · intro i
    rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.lower]
  intro i l
  rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.upper]

theorem stopped (k : Nat) (i : Int) (l : ↑(delay k)<i) : plate k a b i=false := by
  rw [plate,if_neg (by unfold delay at l;omega)]
  have g := QueueVeto.Generated.stopped k true i l
  rwa [QueueVeto.Generated.plate,if_neg (by unfold delay at l;omega)] at g

theorem restored : run (standby q) (Loop.span q)=plate q.k true true :=
  (Queue.Tower.Sentry.Canal.Edge.restored (stopped true true q.k) _).1

private theorem bounded {x : Row} {h : Int} (a : ∀ i>h, x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Queue.Tower.Sentry.Canal.Edge.rewind x h n i=false :=
  (Queue.Tower.Sentry.Canal.Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem finite (i : Int) (l : roof q<i) : standby q i=false := by
  rw [topPosition] at l
  exact bounded (stopped true true q.k) _ _ l

theorem uniform (i : Int) (l : pin q<i) : start q a b i=standby q i := by
  rw [start,if_neg (by omega),if_neg (by omega)]

theorem support (i : Int) (l : roof q<i) : start q a b i=false := by
  rw [uniform q _ _ _ (Int.lt_trans (strict q) l),finite _ _ l]

theorem left : Lower (start q a b) (west q) 2 := by
  have u : Lower (run (standby q) (Loop.span q)) 0 2 := by
    rw [restored];exact (ready true true _).1
  intro i
  have e := Equal.enough q
  rw [start,if_neg (by rw [position];unfold Equal.west;omega),
    if_neg (by rw [position];unfold Equal.west;omega)]
  exact Copper.rewound u i

theorem initial : start q a b (pin q)=a ∧ start q a b (pin q-2)=(!b) := by
  simp [start,show pin q-2≠pin q by omega]

theorem exposed (i : Int) (l : ref.tap (rank q.k)<i) :
    run (start q a b) (entry q) i=anchor i := by
  have f : ∀ j≥i, frame (run (start q a b) (entry q)) (delay q.k) j=
      frame anchor (delay q.k) j := by
    intro j h
    rw [place,position] at l
    have u := sum q
    have e : pin q<j-↑(entry q) := by rw [position];omega
    have m := Ruler.same (a:=pin q+1) (fun i l => uniform q a b i (by omega)) (Loop.span q) (j-↑(entry q)) (by omega)
    rw [frame,frame,restored,plate,if_neg (by omega)] at m
    rw [frame,←run_add,sum,frame,show j+↑(delay q.k)=j-↑(entry q)+↑(Loop.span q) by omega]
    exact m
  exact Queue.Tower.Sentry.Canal.Edge.previous ((show Queue.Tower.Sentry.Canal.Edge.Finite (start q a b) from ⟨_,support q a b⟩).run _)
    ⟨0,empty⟩ f i (by omega)

theorem prior : Approach (start q a b) (Loop.span q) := by
  apply align (e:=entry q)
  · rw [←summit]
    exact support q a b
  intro i l
  exact exposed q a b i (by rw [place,position];omega)

end Rule30.Coupler.Echo
