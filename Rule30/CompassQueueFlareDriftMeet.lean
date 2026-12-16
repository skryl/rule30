import Rule30.CompassQueueFlareDriftResult

/-! A literal pin crosses the moving Drift reader on a later lap. A whole strip of ordinary initial rows can be used. The cells east of the first pin's guard are unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

def station (p : Nat) := 3*p+2
def pos (p : Nat) : Int := 597+858*↑p
def endTime (p : Nat) := 1194+1716*p

/-- A moving probe and an optional parallel offset lane. -/
def offset (q i : Nat) : Int := 585+858*↑q+572*↑i
def point (q i : Nat) : Int := 8+offset q i
def trial (i : Nat) := 572*i+11
def localRow (x : Row) (q i : Nat) := slide (run x (572*i+7)) (offset q i)
def pointValue (x : Row) (q i : Nat) := run x (trial i) (point q i)

def Sent (x : Row) (p : Nat) :=
  ∃y, Mill.Socket.Open y (station p) ∧ x=Mill.Socket.load y (station p) false false true

theorem basePos (p : Nat) : Mill.base (station p)+16=pos p := by
  unfold station Mill.base pos;omega

theorem literal (p : Nat) :
    Sent (board (3*p) false false) p := ⟨bare,(Mill.Socket.ready _).opened,rfl⟩

theorem Sent.arrives (s : Sent x p) :
    Hit (trace x 2) (endTime p) := by
  obtain ⟨y,h,rfl⟩ := s
  have z := h.alarm (z:=false) (a:=false) (b:=true) (c:=false) (by decide)
  rw [Mill.Socket.direct,show Mill.Socket.deadline (station p)=endTime p by
    unfold Mill.Socket.deadline station endTime;omega] at z
  exact z

theorem Sent.first (s : Sent x p) : First (double (trace x 2)) (1194+858*(2*p)) := by
  rw [show 1194+858*(2*p)=endTime p by unfold endTime;omega]
  exact s.arrives.first

theorem Sent.leaves (s : Sent x p) :
    Cut.PulseAt (run x 33) (Mill.base (station p)) false := by
  obtain ⟨y,h,rfl⟩ := s
  have z := h.send (z:=false) (a:=false) (b:=true) (c:=false) (by decide)
  rw [Mill.Socket.change,if_neg (by decide),←run_add] at z
  exact z

theorem Sent.meets (s : Sent x p) (l : 0<i) (e : p=q+i) :
    Cut.PulseAt (localRow x q i) 9 true := by
  have z := s.leaves.flight (22*i-1)
  rw [←run_add,show 33+26*(22*i-1)=572*i+7 by omega,
    show Mill.base (station p)-13*↑(22*i-1:Nat)=9+offset q i by
      unfold Mill.base station offset;omega,
    decide_eq_true (by omega : (22*i-1)%2=1),Bool.false_xor] at z
  rw [localRow,Cut.PulseAt,slideWord]
  refine ⟨?_,z.2⟩
  intro j b
  rw [slide,z.1 _ (by omega)]
  congr 1;omega

theorem pin (h : Contact (localRow x q i) b) : pointValue x q i=(!b) := by
  have c := Cut.read h true
  rw [show Cut.lag true=4 by decide,show Cut.pin true=8 by decide,
    localRow,slideRun,←run_add,slide] at c
  exact c.trans (by cases b <;> rfl)

theorem Sent.high (s : Sent x p) (l : 0<i) (e : p=q+i) :
    pointValue x q i=true := pin (Cut.contact (s.meets l e))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
