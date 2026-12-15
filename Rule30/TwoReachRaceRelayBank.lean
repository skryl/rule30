import Rule30.TwoReachRaceTiming

/-!
A live Compass magnitude drives the first bank opening without a
divisibility requirement. Every lower ray of the continuation is
preserved, whether the initial count is zero or positive.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay
open Feedback.Five
open Arrival (inlet)
open Rotor.Front.Pair.Compass
open DoubleTape
open Receiver.Socket
open Routing.Op (LeftEq)
open Ruler (frame)

def body (b : Setup) (y : Row) := FromRay.install b.bank b.start b.handoff y
def socket (b : Setup) (y : Row) := Arrival.seat false true false (body b y)
def wrap (b : Setup) := decide (b.value+1=4^(b.width+1))
def sent (b : Setup) (x : Row) := Rotor.Front.shift (frame (inlet x) b.handoff) b.start

variable {b : Setup} {x y : Row} {n : Nat}

theorem top (b : Setup) (y : Row) (i : Int) (lo : 184≤i) :
    body b y i=Direction.prepared false true false i := by
  rw [body,FromRay.high _ _ _ _ _ (by unfold Setup.start Transfer.floorRay;omega)]
  exact Transfer.template.top _ _ _ lo

theorem bottom (a : LeftEq x (socket b y)) (i : Int) (hi : i<184) :
    inlet x i=body b y i := by
  have u : Arrival.Equipped x false true false (184-i).toNat (body b y) :=
    fun _ _ h => a _ h
  exact u.load (by omega) hi

theorem safe (v : Row) (i : Int) (t : Nat) : (FromRay.wide v i t).Safe := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  intro j h
  simp [Routing.Op.guard,Packet.agree,Routing.Op.reach,FromRay.wide,Plan.Packed.ones]

theorem installed (a : LeftEq x (socket b y)) : Bank x b.d b.ds := by
  intro i lo hi
  unfold Transfer.width at lo
  rw [a _ hi,socket,Arrival.seat,Arrival.seat]
  have p : Routing.Op.Pins (Rotor.Front.shift (body b y) 184) (18+16*b.ds.length)
      (Rotor.Front.shift b.bank 184) := by
    intro i l h
    exact FromRay.high _ _ _ _ _ (by unfold Setup.start Transfer.floorRay Setup.width;omega)
  rw [FromRay.install,FromRay.install]
  split
  · exact Routing.Op.preserve (safe (Arrival.control false true false) (-7567) 680) p _
      (by change -(↑(2*680+(18+16*b.ds.length):Nat):Int)≤_;omega) (by omega)
  rfl

theorem idle {d : Fin 4} {ds : List (Fin 4)} (s : Transfer.Installed x d ds)
    (g : Direction.Timer x (n+1) false true false) :
    Transfer.Add x ds.length (Transfer.amount d ds) false := by
  obtain ⟨old,pulse,new,low,_⟩ := Transfer.unit g
  have carry := (Transfer.carry g (s.ready g)).1
  obtain ⟨op,last,cl⟩ := (s.train g).correct
  rw [decide_eq_false (by omega : n+1≠0)] at pulse
  rw [pulse] at new low carry
  rw [Bool.false_and] at carry
  rw [carry,Bool.false_and] at last
  rw [carry,last,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at cl
  rw [Bool.toNat_false,Nat.add_zero,s.digit,Nat.mod_eq_of_lt d.isLt] at low
  refine ⟨old,pulse,new,?_,?_,?_⟩
  · rw [Transfer.opening,op,s.digit];rfl
  · rw [Transfer.closing,Transfer.overflow,last,Bool.toNat_false,Nat.mul_zero,
      Nat.add_zero,Nat.add_zero,low,cl];rfl
  rw [Transfer.overflow,last,Bool.false_and]

theorem bank (a : LeftEq x (socket b y)) (r : Record (Arrival.size n) x) :
    Transfer.Add (inlet x) b.width b.value (decide (n=0)) := by
  have u := installed a
  cases n with
  | zero => exact u.direct r
  | succ n =>
    rw [decide_eq_false (by omega : n+1≠0)]
    exact idle u.installed ((Arrival.Equipped.tap u).timer r)

theorem high (a : LeftEq x (socket b y)) :
    Arrival.upper x false true false=body b y := by
  funext i
  rw [Arrival.upper]
  split
  · exact bottom a _ (by assumption)
  exact (top b y _ (by omega)).symm

theorem protect (a : LeftEq x (socket b y)) (r : Record 0 x) (j : Int) (hi : j<182) :
    frame (inlet x) 5922 j=frame (body b y) 5922 j := by
  let z := clear (body b y) (Transfer.marker 1)
  have t : Direction.Timer z 1 false true false := Transfer.mark (top b y) _
  have low (i : Int) (h : i<201) : z i=body b y i :=
    if_neg (by unfold Transfer.marker rightCell;omega)
  have same (i : Int) (l : -1≤i) :
      Rotor.Front.shift (body b y) 201 i=Rotor.Front.shift (Direction.prepared false true false) 201 i :=
    top b y _ (by omega)
  have e := Direction.prepared.edge false true false
  have edge : Rightmost (Rotor.Front.shift (body b y) 201) (stock 820) (-1) :=
    ⟨by rw [same _ (by decide)];exact e.1,fun i h => (same i (by omega)).trans (e.2 _ h)⟩
  have eq (i : Int) (l : i<201) : z i=shadow x i := by
    by_cases bot : i<184
    · rw [low _ l,shadow,if_pos bot,bottom a _ bot]
    exact (t.2 _ (by omega) l).trans ((timer x).2 _ (by omega) l).symm
  rw [common (Arrival.Equipped.tap (installed a)) r _ (by omega),
    ←Transfer.unaltered t (timer x) (by decide) eq _ (by decide) _ hi]
  exact t.1.sameLower edge low _ (by decide) _ (by omega)

theorem pass (a : LeftEq x (socket b y)) (r : Record (Arrival.size n) x) :
    LeftEq (sent b x) y ∧ sent b x 0=(decide (n=0) && wrap b) ∧ sent b x 1=true := by
  have u := installed a
  have tap := Arrival.Equipped.tap u
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [sent,Rotor.Front.shift,← Int.add_sub_cancel i b.start,
      show i+b.start-b.start+b.start=i+b.start by omega]
    refine Eq.trans ?_ (FromRay.low b.bank b.start b.handoff y _ (by omega))
    change _=frame (body b y) b.handoff (i+b.start)
    have one (j : Int) (hj : j<182) :
        frame (inlet x) 5922 j=frame (body b y) 5922 j := by
      cases n with
      | zero => exact protect a r j hj
      | succ n => rw [tap.screen r (by omega) (by omega),high a]
    rw [show b.handoff=5922+(8+8*b.width) by unfold Setup.handoff;omega,Ruler.add,Ruler.add (body b y)]
    apply light_cone
    intro k low u
    exact one _ (by unfold Setup.start Transfer.floorRay at u;omega)
  · have c := (bank a r).2.2.2.2.2
    rw [Transfer.overflow,Direction.Cascade.last,←Ruler.add] at c
    rw [sent,Rotor.Front.shift,Int.zero_add]
    exact c
  rw [sent,Rotor.Front.shift,Int.add_comm]
  cases n with
  | zero =>
    have z := u.guard (n:=0) (m:=0) (by rw [Nat.mul_zero];exact r) (Nat.le_refl _)
    rwa [Nat.mul_zero,Ruler.origin] at z
  | succ n =>
    have f (i : Int) (h : b.start≤i) : body b y i=b.bank i := FromRay.high _ _ _ _ _ h
    rw [←b.resting.2,←Ruler.same f b.handoff _ (by omega),
      show b.handoff=5922+(8+8*b.width) by unfold Setup.handoff;omega,Ruler.add,Ruler.add (body b y)]
    apply light_cone
    intro i bot top
    rw [tap.screen r (by omega) (by unfold Setup.start Transfer.floorRay at top;omega),high a]

end Rule30.Two.Reach.Race.Timed.Relay
