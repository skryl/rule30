import Rule30.TrackSpoolSpindleWatchFourLatchRun

/-!
Launch the alternating two-pin controller on an ordinary Rule 30
row driven by the Watch sweep, with ultimately periodic tails.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Latch
open Ruler (frame)
open StripPlan.Ring (Regular Eventual field)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5400

def seed (c : Stage) (b : Bool) : Row := fun i =>
  if i<0 then c.pack (field layout 0) (-1-i).toNat
  else if i<8 then (letter b).testBit i.toNat else false


def bits (c : Stage) (b : Bool) : Bits :=
  let x := turn c.resident c.cycles
  (x,x ^^ c.signal b)

def Init (z : Row) (j : Int) (a b : Bool) :=
  Pair z j a b ∧ StripPlan.Ring.Loaded z j layout 0

theorem startStock (c : Stage) (b : Bool) :
    Mounted (seed c b) 0 b c ∧
    Init (frame (seed c b) c.ticks) (origin c) (turn c.resident c.cycles) (c.signal b) := by
  have z : X (seed c b) 0 b := by
    intro i l
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  have u (m : Nat) : Stock (seed c b) 0 (c.pack (field layout 0)) (c.width+m) := by
    intro i _
    rw [seed,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]
  have h := (mount z (u 0)).1
  have v := h.ready.pair
  rw [Stage.atPort] at v
  refine ⟨h,v,?_⟩
  intro i
  have s := h.ready.restored (mount z (u (i+1))).2
  rw [Stage.atPort] at s
  exact s i (by omega)


theorem start (c : Stage) (b : Bool) :
    Active (frame (seed c b) (c.ticks+12)) (origin c-18) 0 (bits c b) := by
  rw [Ruler.add]
  have h := (startStock c b).2
  have g := h.2.ready positive 1
  rw [StripPlan.Ring.parts] at g
  refine ⟨?_,?_⟩
  · have a : key (bits c b).1 (bits c b).2=state (turn c.resident c.cycles) (c.signal b) := by
      unfold bits
      cases turn c.resident c.cycles <;> cases c.signal b <;> decide
    rw [a]
    exact (receive h.1 g).1
  apply h.2.next positive
  intro i l
  change i+18<24 at l
  rw [h.1 i (by omega)]
  exact (by decide : ∀a b : Bool,∀i : Fin 6,(pair a b).testBit i.val=false) _ _ ⟨_,by omega⟩

theorem forever (c : Stage) (b : Bool) (n : Nat) :
    Active (frame (seed c b) (c.ticks+12+stamp n)) (origin c-18-↑(shift n)) n
      (states 0 (bits c b) n) := by
  rw [Ruler.add]
  have h := (start c b).run n
  rw [Nat.zero_add,show stamp 0=0 by rfl,show shift 0=0 by rfl,Nat.sub_zero,Nat.sub_zero] at h
  exact h

theorem repeated : Eventual layout 1 2 := by
  refine ⟨by decide,?_⟩
  intro i e
  cases i with
  | zero => omega
  | succ i =>
    rw [show i+1+2=i+2+1 by omega,layout,layout,phase,phase,show (i+2)%2=i%2 by omega]

theorem west (c : Stage) :
    Regular (c.pack (field layout 0)) := by
  have p := StripPlan.Ring.regularField repeated 0
  obtain ⟨m,d,r,f⟩ := p.before (contact c.resident c.cycles) 0 c.ticks
  refine ⟨m+c.width,d,r,?_⟩
  intro i e
  have u : c.pitch≤c.width := by unfold Stage.width;omega
  rw [Stage.pack,Stage.pack,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show i+d-c.width=i-c.width+d by omega]
  exact f _ (by omega)

theorem background (c : Stage) :
    ∃m d,0<d ∧ ∀b : Bool,∀i : Nat,
      seed c b (-1-↑(m+i+d:Nat))=seed c b (-1-↑(m+i:Nat)) := by
  obtain ⟨m,d,p,v⟩ := west c
  refine ⟨m,d,p,?_⟩
  intro b i
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show (-1-(-1-↑(m+i+d:Nat):Int)).toNat=m+i+d by omega,
    show (-1-(-1-↑(m+i:Nat):Int)).toNat=m+i by omega]
  exact v _ (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four.Latch
