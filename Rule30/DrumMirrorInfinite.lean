import Rule30.DrumMirrorStream

/-! The registered wire accepts infinitely many bursts. Every initial
cell of the left tail can be computed from a finite part of the script.
The controlled tail is independent of all future data. -/
namespace Rule30.DrumMirror.Rail.Infinite
open Routing.Op (Pins)
open Two.Feedback.Control.Dense (cmd)
open Recurrent (frame)
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev Plan := Nat → Request

def segment (f : Plan) (i : Nat) : Nat → List Request
  | 0 => []
  | n+1 => f i::segment f (i+1) n

def material (p : Bool) (f : Plan) (i : Nat) : Row := fun j =>
  code (tape p (segment f i (-j).toNat)) j

def origin (p : Bool) (f : Plan) : Row := fun j =>
  if j<0 then material p f 0 j else if j<26 then initial.testBit j.toNat else false

def row (p : Bool) (f : Plan) := shift (origin p f) (-7)

def epoch (f : Plan) (i : Nat) := elapsed (segment f 0 i)

variable {x y : Row} {p : Bool} {f g : Plan} {k n : Nat}

theorem fill_agree (o : Routing.Op) (h : Pins x n y) : o.fill x n=o.fill y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun j lo hi => h j (by omega) hi)
    funext j
    simp only [Routing.Op.fill,e,h (-(n:Int)-1) (by omega) (by omega)]

theorem untouched (o : Routing.Op) (x : Row) (a : k≤n) (j : Int)
    (lo : -(o.width:Int)-k≤j) : o.fill x n j=o.fill x k j := by
  induction n with
  | zero => rw [show k=0 by omega]
  | succ n ih =>
    by_cases l : k≤n
    · simp only [Routing.Op.fill,if_neg (by omega : j≠ -(n:Int)-1-o.width),ih l]
    rw [show k=n+1 by omega]

theorem fixed (qs ys : List Nat) :
    Pins (code (qs++ys)) (19*qs.length) (code qs) := by
  induction qs with
  | nil => intro i lo hi;rw [List.length_nil] at lo;omega
  | cons q qs ih =>
    rw [List.cons_append,code,code,List.length_cons,List.length_append]
    intro i lo hi
    rw [untouched (cmd q) (code (qs++ys)) (k:=19*qs.length) (by omega) i
      (by change -(19:Int)-↑(19*qs.length:Nat)≤i;omega),fill_agree _ ih]

theorem split (f : Plan) (i n m : Nat) :
    segment f i (n+m)=segment f i n++segment f (i+n) m := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    rw [Nat.succ_add,segment,segment,ih,List.cons_append,show i+1+n=i+(n+1) by omega]

theorem join (p : Bool) (a b : List Request) : tape p (a++b)=tape p a++tape p b := by
  induction a with
  | nil => rfl
  | cons r a ih => rw [List.cons_append,tape,tape,ih,List.append_assoc]

theorem length (f : Plan) (i n : Nat) : n≤elapsed (segment f i n) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [segment,elapsed,blocks]
    have z := ih (i+1)
    omega

theorem extend (p : Bool) (f : Plan) (i n m : Nat) :
    Pins (code (tape p (segment f i (n+m)))) (19*(tape p (segment f i n)).length)
      (code (tape p (segment f i n))) := by
  rw [split,join]
  exact fixed _ _

theorem supplies (p : Bool) (f : Plan) (i n : Nat) :
    Tape (material p f i) (tape p (segment f i n)) := by
  intro j lo hi
  let m := (-j).toNat
  have a := extend p f i n m j lo hi
  have b := extend p f i m n j (by
    rw [length_tape]
    have z := length f i m
    unfold m at *
    omega) hi
  rw [Nat.add_comm m n] at b
  exact b.symm.trans a

theorem beginning (p : Bool) (f : Plan) (n : Nat) :
    Ready (origin p f) (tape p (segment f 0 n)) := by
  constructor
  · intro i l h
    rw [origin,if_pos h]
    exact supplies p f 0 n i l h
  intro i h
  rw [origin,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem physical (p : Bool) (f : Plan) : shift (row p f) 7=origin p f := by
  funext i
  rw [shift,row,shift,show i-7- -7=i by omega]

theorem east (p : Bool) (f : Plan) (i : Int) (hi : 19≤i) : row p f i=false := by
  rw [row,shift,origin,if_neg (by omega),if_neg (by omega)]

theorem atStage (p : Bool) (f : Plan) (i n : Nat) :
    Ready (drive (origin p f) (segment f 0 i)) (tape p (segment f i n)) := by
  have u := beginning p f (i+n)
  rw [split,Nat.zero_add] at u
  exact u.follow

theorem atFrame (f : Plan) (i n : Nat) :
    Ready (frame (origin true f) (3*epoch f i)) (tape true (segment f i n)) := by
  have u := beginning true f (i+n)
  rw [split,Nat.zero_add] at u
  exact u.plain

theorem controls (f : Plan) (i : Nat) (k : Fin 3) :
    read (drive (shift (row false f) 7) (segment f 0 i)) (f i) k=(f i).data.val.testBit k.val := by
  have h := atStage false f i 1
  rw [segment,tape] at h
  rw [physical]
  exact h.deliver k

theorem autonomous (f : Plan) (i : Nat) (k : Fin 3) :
    let a := epoch f i+k.val
    let b := epoch f i+lag (f i).delay+3*k.val
    run (row true f) (39*a+8) (site a)=(f i).data.val.testBit k.val ∧
    run (row true f) (39*b) (site b)=(f i).data.val.testBit k.val := by
  have u := atFrame f i 1
  rw [segment,tape,← physical] at u
  have s := u.supplied k
  have a := u.arrival k
  rw [time] at s
  rw [← Recurrent.frame_add,← Nat.mul_add,frame,shifted] at a
  constructor
  · refine Eq.trans ?_ s
    unfold site
    congr 1 <;> omega
  refine Eq.trans ?_ a
  unfold site
  congr 1 <;> omega

end Rule30.DrumMirror.Rail.Infinite
