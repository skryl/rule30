import Rule30.CompassQueueFlareCoupleCode

/-! The upper panel is testable using the original program clock,
the absolute register cut and the input length. No initial tape
bits or numerical age enter the reference geometry. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
open Pulse (Word)
open CTS (Program initial next)
open Focus.Path (seed)
open ForwardLoom.Switch (Tape)

variable (p : Program) (w : Tape) (b : Register) (v : Word)

def view (a : Int) (n : Nat) (x : Row) : Row :=
  fun i => x (i-((seed p).tap (3*n+3)-a))

def accepts (a : Int) (n : Nat) (x : Row) (c : Word) :=
  (seed p).parse (view p a n x) 0 c

theorem visible (t : Nat) (i : Int) (l : (seed p).tap (depth v)≤i) :
    view p (ForwardLoom.Switch.Couple.cut w) v.length ((clock p w b v).row t) i=
      (seed p).row (launch 0 v+t) i := by
  have g : (seed p).tap (3*v.length+3)-ForwardLoom.Switch.Couple.cut w=lift p w v := by
    rw [lift,ForwardLoom.Switch.Couple.displacement,depth,Fast.precision,Nat.zero_add]
  rw [view,g,kept _ _ _ _ _ _ (by unfold lift ForwardLoom.Switch.Couple.displacement;omega),
    Int.sub_add_cancel]

theorem initialTape (c : Word) (h : c.length≤v.length) :
    accepts p (ForwardLoom.Switch.Couple.cut w) v.length (board p w b v) c=true ↔ c=v := by
  let q := seed p
  let x := view p (ForwardLoom.Switch.Couple.cut w) v.length (board p w b v)
  have a : ∀ i>q.tap (depth c),x i=q.row (launch 0 v) i := by
    intro i hi
    have l : q.tap (depth v)≤q.tap (depth c) := by
      have g : depth c≤depth v := by unfold depth Fast.precision;omega
      rcases Nat.lt_or_eq_of_le g with u|u
      · exact Int.le_of_lt (q.decreasing u)
      rw [u];omega
    have e := visible p w b v 0 i (Int.le_of_lt (Int.lt_of_le_of_lt l hi))
    rw [(clock p w b v).zero] at e
    exact e
  have z : q.parse (q.row (launch 0 v)) 0 c=true ↔ c=v := by
    rw [q.parsed (n:=launch 0 v) (j:=0) (u:=v) (by change 0+_= _;omega)]
    simp
  rw [←z]
  change q.parse x 0 c=true ↔ _
  rw [Fast.Clock.parse,Fast.Clock.parse,Fast.Clock.check,Fast.Clock.check,q.band,q.band]
  exact forall_congr' fun i => forall_congr' fun hi => forall_congr'
    fun _ => by rw [a _ hi]

theorem installed (ops : Word → Tape) (init : Word → Register) :
    (code p ops init).row v=(clock p (ops v) (init v) v).x :=
  encoded p v ops init

theorem interpreter (target : Plan.Target) (ops : Word → Tape) (init : Word → Register) :
    Halts next target.marked (initial target.prog v) ↔
      ∃ i,(clock target.prog (ops v) (init v) v).RawReport
        (Fast.shape target.prog) target.mark.val i 0 :=
  Fast.Clock.rawObserver _ (loaded ..) rfl

theorem detector (ops : Word → Tape) (init : Word → Register) :
    Prefix.alarm.eventually ((code p ops init).row v) ↔
      (ops v).foldl ForwardLoom.Switch.act (init v)=.first := by
  rw [encoded]
  exact ForwardLoom.Switch.Couple.event ..

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Couple
