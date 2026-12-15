import Rule30.CompassBellApertureSevenSoundPortPilotSlot

/-! The aperture sits at the genuine tap of the raw Queue. All moving
reads in the computation use the same header, clock and physical row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Slot
open Compass.Pulse (Word)
open Latch (train translate move power form)
open Ruler (frame)
open Fast (Clock)

variable (s : Slot)

def baseClock (w : Word) : Clock where
  x := s.row w
  d := s.root
  P := (train s.z).period
  E := Queue.launch 0 w
  B := fun j => witness 0 s.root ((train s.z).period*2^j)
  H := by
    intro i hi
    have a := s.intact w 1 i hi
    rwa [Nat.mul_one,←s.start w i hi] at a
  L := by
    intro j
    rw [Latch.power,←Nat.pow_add]
    exact (s.back w).changed s.root _

def clock (w : Word) : Clock where
  x := s.row w
  d := s.root
  P := s.period
  E := Queue.launch 0 w
  B := (s.baseClock w).distance
  H := by
    intro i hi
    exact ((s.baseClock w).fixed s.factor i hi)
  L := by
    intro j
    have h : Rightmost (frame (s.row w) ((train s.z).period*2^j))
        (s.row w) ((s.baseClock w).tap j) := (s.baseClock w).change _
    rw [period,Nat.mul_right_comm]
    exact (Odd.multiple h (turn (train s.z) s.j).toNat).1

theorem retrieve (i : Int) (h : 0<i) :
    frame (Latch.seed s.z) (s.period-1) i=form s.z i := by
  have z : s.period-1=(train s.z).period*(2*(turn (train s.z) s.j).toNat)+
      ((train s.z).period-1) := by
    have a := (train s.z).active
    unfold period factor scale
    rw [Nat.mul_succ]
    omega
  rw [z,Ruler.add]
  apply Eq.trans _ (Latch.retrieve s.z i h)
  exact Ruler.same (a:=0) ((train s.z).reset _) _ _ (by omega)

theorem header (w : Word) : (s.clock w).table s.z.length (s.row w)=s.z := by
  apply List.ext_getElem
  · simp [Clock.table]
  intro i hi hj
  simp only [Clock.table,List.getElem_ofFn]
  rw [show (s.clock w).d=s.root by rfl,show (s.clock w).P=s.period by rfl,
    Ruler.same (s.start w) _ _ (by omega),frame,move,translate,
    show s.root+1+↑i+↑(s.period-1:Nat)-s.root=↑i+1+↑(s.period-1:Nat) by omega,
    ←frame, s.retrieve _ (by omega),form,HeadSplit.header,if_neg (by omega),
    if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

theorem loaded (p : CTS.Program) (e : s.z=Fast.raw p) (w : Word) :
    (s.clock w).Loaded p := by
  rw [Clock.Loaded,←e]
  exact s.header w

theorem changed (w : Word) :
    Rightmost ((s.clock w).row (2^(s.j+2))) (s.row w) s.pin := by
  have a := displacement (train s.z) (s.j+2) (s.age w)
  have q := s.high w 0
  rw [Nat.mul_zero,Ruler.origin,Nat.add_zero] at q
  change Rightmost (frame (s.row w) (s.period*2^(s.j+2))) (s.row w) s.pin
  rw [period,Nat.mul_right_comm]
  apply Odd.multiple (k:=(turn (train s.z) s.j).toNat)
  constructor
  · rw [s.high _ _ _ (Int.le_refl _),q _ (Int.le_refl _),
      show s.pin-s.root=(train s.z).ray (s.j+2) by unfold root;omega]
    exact a.1
  intro i hi
  rw [s.high _ _ _ (by omega),q _ (by omega)]
  exact a.2 _ (by unfold root;omega)

theorem focus (w : Word) : (s.clock w).tap (s.j+2)=s.pin :=
  ((s.clock w).change _).unique (s.changed w)

theorem literal {w v : Word} (a : Queue.launch 0 w+s.u=Queue.launch s.j v) :
    (s.clock w).row s.u ((s.clock w).tap (s.j+2))=v.isEmpty := by
  rw [s.focus,Clock.row,frame,show (s.clock w).P*s.u=s.time from rfl,
    show s.pin+↑s.time=s.base+31 by unfold pin;omega]
  exact s.tip a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Slot
