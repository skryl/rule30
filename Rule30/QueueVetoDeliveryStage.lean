import Rule30.QueueVetoDeliveryPath

/-! Fit both generated taps and their collision gate. The row below
the gate is chosen so its output feeds the Canal sender. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open HiddenTile

structure Stage where
  x : Row
  r : Int
  T : Nat
  flips : Rightmost (frame x T) x r
  a : Bool
  b : Bool

namespace Stage
variable (s : Stage)

def lane : Row := fun i => if s.r<i then s.x i else if i=s.r then s.a else false
def g := Copper.Dart.floorGap s.lane s.r s.T
def l := toe s.r s.g
def j := mouth s.r s.g
def endAt := duration s.g
def pair : Row := fun i => if i=s.l then s.b else s.lane i
def tongue : Row := fun i => (base (kind s.g)).testBit (i-s.j).toNat
def raw := Copper.stitch s.pair s.tongue s.l (flight s.g)
def plate := Copper.plug s.raw s.j s.endAt

theorem next : 0<s.g ∧ s.g≤4*s.T ∧
    Rightmost (frame s.lane (s.T+s.T)) s.lane s.l :=
  Copper.Dart.gap (Copper.GuardMeet.transfer s.flips
    (y:=s.lane) (fun i p => by rw [lane,if_pos p])) (fun i p => by
      rw [lane,if_neg (by omega),if_neg (by omega)])

theorem distances : s.j<s.l ∧ s.l<s.r ∧ s.l≤s.j+7 ∧ s.endAt≤2*s.T+5 := by
  have p := s.next
  have z := limits (kind s.g)
  unfold j l mouth toe endAt duration flight
  omega

theorem kept (i : Int) (e : s.l<i) : s.plate i=s.lane i := by
  have p := s.distances
  rw [plate,Copper.plug,Copper.upper _ _ _ _ _ (by omega),
    raw,Copper.upper _ _ _ _ _ (by omega),pair,if_neg (by omega)]

theorem above (i : Int) (e : s.r<i) : s.plate i=s.x i := by
  have p := s.distances
  rw [s.kept _ (by omega),lane,if_pos e]

theorem changed : Rightmost (frame s.plate s.T) s.plate s.r ∧
    Rightmost (frame s.plate (s.T+s.T)) s.plate s.l :=
  ⟨Copper.GuardMeet.transfer s.flips s.above,
    Copper.GuardMeet.transfer s.next.2.2 s.kept⟩

theorem path : Passage s.plate s.r s.g s.a s.b := by
  have p := s.distances
  refine ⟨s.next.1,?_,?_,?_,?_⟩
  · rw [s.kept _ p.2.1,lane,if_neg (by omega),if_pos rfl]
  · change s.plate s.l=s.b
    rw [plate,Copper.plug,Copper.upper _ _ _ _ _ (by omega),
      raw,Copper.upper _ _ _ _ _ (by omega),pair,if_pos rfl]
  · intro i l h
    rw [s.kept i l,lane,if_neg (by omega),if_neg (by omega)]
  change Strip (frame s.plate (flight s.g)) s.j _ _
  intro i v
  have u : s.j+↑i<s.l := by unfold j l mouth;omega
  rw [plate,Copper.plug,Ruler.same (Copper.upper _ _ _ _) _ _ (by omega),
      raw,Copper.lower _ _ _ _ _ u,tongue,show (s.j+↑i-s.j).toNat=i by omega]

theorem panel : Coupler.Panel (frame s.plate s.endAt) (s.j-31) :=
  (Coupler.panel _ true).free (fun i u => Copper.lower _ _ _ _ _ (by omega))

theorem field : Lower s.plate (s.j-31+↑s.endAt-41*↑s.endAt) 4 :=
  Copper.rewound (Copper.fit s.raw s.j s.endAt).1.1

end Stage
end Rule30.QueueVeto.Delivery
