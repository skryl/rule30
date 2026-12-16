import Rule30.DoubleRelayReelStock

/-!
A four-site Rule 110 ring moving three sites west every five ticks.
All sixteen starts use the same period-14 western tail and a single
western boundary cell. A local bijection on four adjacent sites gives
the ring digits. Each digit can also be read at one of four individual
spacetime points, using a complement for B and D.
-/
namespace Rule30.DoubleRelay.Reel.Four
open Packet Routing Routing.Op
set_option Elab.async false

abbrev State := Bool × Bool × Bool × Bool
def number (s : State) :=
  8*s.1.toNat+4*s.2.1.toNat+2*s.2.2.1.toNat+s.2.2.2.toNat
def code (s : State) : Nat :=
  [28369,7202,20058,11313,28875,2139,21073,16081,
   61190,41041,50567,40145,61569,48849,56529,34433][number s]!

def update (s : State) : State :=
  let (a,b,c,d) := s
  (rule d a b,rule a b c,rule b c d,rule c d a)
def states (s : State) : Nat → State
  | 0 => s
  | k+1 => update (states s k)

def window (x : Row) : State := (x 12,x 13,x 14,x 15)
def unpack (p : State) : State :=
  let (u,v,w,z) := p
  (z,!(localRule u v w),localRule v w z,!w)
def pack (s : State) : State :=
  let (a,b,c,d) := s
  let v := c ^^ ((!d) || a)
  ((!b) ^^ (v || (!d)),v,!d,a)
def read (x : Row) : State := (x 15,!(run x 1 13),run x 1 14,!x 14)
def packet (x : Row) (s : State) := Has x 0 16 (code s)
def command : Op := ⟨5,8,175,4⟩
def base : Row := fun i => (3011:Nat).testBit (i%14).toNat
def west : Row := fun i => if i = -1 then true else base i
def seed (s : State) (r : Row) : Row := fun i =>
  if i<0 then west i else if i<16 then (code s).testBit i.toNat else r i
def frame (x : Row) (k : Nat) := visit 5 3 x k

structure Live (x : Row) (s : State) : Prop where
  left : LeftEq x west
  here : packet x s

variable {x : Row} {s : State}

theorem bijection (s : State) : unpack (pack s)=s ∧ pack (unpack s)=s := by
  obtain ⟨a,b,c,d⟩ := s
  decide +revert +kernel

theorem localRead (x : Row) : read x=unpack (window x) := rfl

theorem decode (s : State) :
    ((code s).testBit 12,(code s).testBit 13,(code s).testBit 14,(code s).testBit 15)=pack s := by
  obtain ⟨a,b,c,d⟩ := s
  decide +revert +kernel

theorem packet.window (h : packet x s) : Four.window x=pack s := by
  have a : x 12=(code s).testBit 12 := (h 12 (by decide)).symm
  have b : x 13=(code s).testBit 13 := (h 13 (by decide)).symm
  have c : x 14=(code s).testBit 14 := (h 14 (by decide)).symm
  have d : x 15=(code s).testBit 15 := (h 15 (by decide)).symm
  rw [Four.window,a,b,c,d,decode]

theorem packet.read (h : packet x s) : Four.read x=s := by
  rw [localRead,h.window,(bijection s).1]

theorem safe : command.Safe := by constructor <;> decide +kernel

theorem periodic (i : Int) (hi : i < -1) : west (i-14)=west i := by
  rw [west,west,if_neg (by omega),if_neg (by omega),base,base,show (i-14)%14=i%14 by omega]

theorem present : command.Present west := by
  have e (j : Fin 8) : (175:Nat).testBit j.val=west (-8+j.val) :=
    by decide +revert +kernel
  exact fun i hi => e ⟨i,hi⟩

private theorem periodCheck (i : Fin 14) : run base 5 (i.val-3)=base i.val := by
  decide +revert +kernel

private theorem returnsBase (i : Int) : run base 5 (i-3)=base i := by
  let j : Fin 14 := ⟨(i%14).toNat,by omega⟩
  have e (k : Int) : base (i+k)=base (j.val+k) := by
    unfold base
    rw [Int.add_emod i k,Int.add_emod (j.val:Int) k,show (↑j.val:Int)%14=i%14 by dsimp [j];omega]
  have u : run base 5 (i-3)=run base 5 (j.val-3) := by
    have shift (t : Nat) (k : Int) : run base t (i+k)=run base t (j.val+k) := by
      induction t generalizing k with
      | zero => exact e k
      | succ t ih =>
        simp only [run,Rule30.step,Int.add_sub_assoc,Int.add_assoc,ih]
    exact shift 5 (-3)
  rw [u,periodCheck]
  simpa using (e 0).symm

theorem leftSame {x y : Row} {j : Int} (e : ∀ i, i<j → x i=y i)
    (t : Nat) (i : Int) (h : i+t<j) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact e i (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem returns : LeftEq (command.turn west) west := by
  intro i hi
  change run west 5 (i+(5:Int)-8)=west i
  rw [show i+(5:Int)-8=i-3 by omega]
  by_cases l : i < -3
  · have z (i : Int) (hi : i < -1) : west i=base i := if_neg (by omega)
    rw [leftSame z 5 (i-3) (by omega),returnsBase,z i (by omega)]
  · have limited (a : Fin 3) : run west 5 (a.val-3-3)=west (a.val-3) :=
      by decide +revert +kernel
    let a : Fin 3 := ⟨(i+3).toNat, by omega⟩
    simpa only [show (a.val:Int)-3=i by dsimp [a];omega] using limited a

theorem Left (l : LeftEq x west) : LeftEq (command.turn x) west :=
  (LeftEq.trans (shield safe (present.other l) l) returns)

private theorem transition (s : State) (e : Fin 4) :
    command.gate 16 (code s) (code (update s)) e.val=true := by
  obtain ⟨a,b,c,d⟩ := s
  decide +revert +kernel

theorem Live.step (h : Live x s) : Live (command.turn x) (update s) :=
  ⟨Left h.left,act safe (present.other h.left) h.here (transition _)⟩

theorem start (s : State) (r : Row) : Live (seed s r) s := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

theorem step (x : Row) : frame x 1=command.turn x := by
  funext j
  change run x 5 (j-3*(1:Int))=run x 5 (j+(5:Int)-8)
  congr 1
  omega

theorem Live.again (h : Live x s) (k : Nat) : Live (frame x k) (states s k) := by
  induction k with
  | zero => rwa [frame,visit_zero,states]
  | succ k ih =>
    rw [frame,visit_add,states]
    change Live (frame (frame x k) 1) _
    rw [Four.step]
    exact ih.step

theorem Live.report (h : Live x s) (k : Nat) :
    (run x (5*k) (15-3*(k:Int)),!(run x (5*k+1) (13-3*(k:Int))),
      run x (5*k+1) (14-3*(k:Int)),!(run x (5*k) (14-3*(k:Int))))=states s k := by
  have w := (h.again k).here.read
  rw [read,frame,view,view] at w
  exact w

theorem sweep (s : State) (r : Row) (k : Nat) :
    read (frame (seed s r) k)=states s k := ((start s r).again k).here.read

theorem Live.feedback (h : Live x s) (k : Nat) :
    read (frame x (k+1))=update (read (frame x k)) := by
  rw [(h.again (k+1)).here.read,(h.again k).here.read,states]

end Rule30.DoubleRelay.Reel.Four
