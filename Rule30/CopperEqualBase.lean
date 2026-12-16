import Rule30.CopperLoopResult

/-! Rewind a quiet target with just the contact high. The sole
variable initial cell copies a bit directly. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

variable (q : Setup)

def date := Loop.span q-1
def pin := Loop.ray q+1
def roof := Loop.roof q+1
def west : Int := 0-41*↑(Loop.span q)
def target := Loop.edited (Loop.plate q.k false)
def standby := Edge.rewind (target q) (↑(delay q.k)) (Loop.span q)
def start (b : Bool) : Row := fun i => if i=pin q then b else standby q i

theorem plenty : delay q.k≤Loop.span q := by
  have a := Loop.budget q
  unfold Loop.lag Loop.date at a
  omega

theorem enough : 31≤Loop.span q := by
  have a := plenty q
  unfold delay at a
  omega

theorem full : date q+1=Loop.span q := Nat.sub_add_cancel (by have := enough q;omega)

theorem position : pin q=31-↑(Loop.span q) := by
  rw [pin,Loop.ray,Loop.date];omega

theorem contact : pin q+↑(date q)=30 := by rw [position];have := full q;omega

theorem topPosition : roof q=↑(delay q.k)-↑(Loop.span q) := by
  rw [roof,Loop.roof,Loop.date];omega

theorem strict : pin q<roof q := by
  rw [pin,roof];have := Loop.strict q;omega

theorem stopped (i : Int) (l : ↑(delay q.k)<i) : target q i=false := by
  rw [target,Loop.edited,if_neg (by unfold delay at l;omega),Loop.stopped _ _ _ l]

theorem restored : run (standby q) (Loop.span q)=target q :=
  (Edge.restored (stopped q) _).1

private theorem bounded {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem finite (i : Int) (l : roof q<i) : standby q i=false := by
  rw [topPosition] at l
  exact bounded (stopped q) _ _ l

theorem upper (i : Int) (l : pin q<i) :
    standby q i=run (Loop.start q true) 1 i := by
  have e : ∀ j≥i, frame (standby q) (Loop.span q) j=
      frame (run (Loop.start q true) 1) (Loop.span q) j := by
    intro j h
    rw [frame,frame,←run_add,Nat.add_comm 1,Loop.idle,restored,
      show Loop.span q+1=Loop.date q from rfl,Loop.restored]
    have u : 31<j+↑(Loop.span q) := by rw [position] at l;omega
    rw [target,Loop.edited,if_neg (by omega),Loop.otherSites q.k _ (.inr u)]
  exact Edge.previous ⟨_,finite q⟩ ((Loop.size q true).run _) e i (by omega)

theorem leftBase : Lower (standby q) (west q) 4 := by
  have h : Lower (run (standby q) (Loop.span q)) 0 4 := by
    rw [restored]
    intro i
    rw [target,Loop.edited,if_neg (by omega),Loop.floor]
  exact Copper.rewound h

theorem high : target q 31=true := by rw [target,Loop.edited,if_pos rfl]

variable (b : Bool)

theorem left : Lower (start q b) (west q) 4 := by
  intro i
  rw [start,if_neg (by rw [position];unfold west;omega),leftBase]

theorem support (i : Int) (l : roof q<i) : start q b i=false := by
  rw [start,if_neg (by have := strict q;omega),finite _ _ l]

theorem ahead (i : Int) (l : pin q<i) :
    start q b i=run (Loop.start q true) 1 i := by
  rw [start,if_neg (by omega),upper _ _ l]

theorem initial : start q b (pin q)=b := by rw [start,if_pos rfl]

theorem oneCell (i : Int) : start q false i=(start q true i ^^ decide (i=pin q)) := by
  by_cases e : i=pin q <;> simp [start,e]

theorem top : start q b (roof q)=true := by
  rw [ahead q b _ (strict q),roof,run,step,run,Int.add_sub_cancel,Loop.top,
    Loop.support q true _ (by omega),Loop.support q true _ (by omega)]
  rfl

end Rule30.Copper.Equal
