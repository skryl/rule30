import Rule30.DoubleLiveRouteMixScale
import Rule30.DoubleLiveRouteStripes

/-!
The mixed board repeats identical program headers and two identical
raw unary data blocks. Header entries contain both possible next
labels. The data tests depend only on n and capacity. The other train
depends only on the program and the capacity. Neither is given a
trajectory, pass count or sequence of branches.
-/
namespace Rule30.Two.Mix
open Quotient Double.Live

structure Pair where
  first : Bool
  second : Bool
  high : Bool
  low : Bool

def blank : Pair := ⟨false,false,false,false⟩
def headers (count : Nat) := (count+2)*count
def period (count m : Nat) := headers count+2*width m
def length (count m : Nat) := period count m*horizon count m

variable {count m n t j k r x : Nat} {p : Program (Fin count)} {z : Row}

def header (v : Option (Order (Fin count))) (i : Nat) : Pair :=
  if i=0 then ⟨v.isNone,false,true,false⟩
  else match v with
    | none => blank
    | some u =>
      if i=1 then ⟨decide (u.d=1),false,false,false⟩
      else ⟨decide (i=u.yes.val+2),decide (i=u.no.val+2),false,false⟩

/-- A geometric divisibility ruler. At the contact j=S·n the
positions j+2r, j+2r+1 test the two divisors for index r. -/
def ruler (m j : Nat) : Bool :=
  let s := stretch m
  let i := j%s
  let v := s*(j/s)/unit m (i/2)
  decide (v%(i%2+2)=0)

def data (m n j : Nat) : Pair :=
  ⟨ruler m j,true,decide (j≤size m n),decide (j<size m n)⟩

def frame (p : Program (Fin count)) (m n j : Nat) : Pair :=
  if h : j/(count+2)<count then header (p ⟨_,h⟩) (j%(count+2))
  else data m n ((j-headers count)%width m)

def packet (p : Program (Fin count)) (m n k : Nat) : Pair :=
  if k<length count m then frame p m n (k%period count m) else blank

def first (p : Program (Fin count)) (m n : Nat) : Train := fun t =>
  let v := packet p m n (t/2)
  if t%2=0 then v.first else v.second

def second (p : Program (Fin count)) (m n : Nat) : Train := fun t =>
  let v := packet p m n (t/2)
  if t%2=0 then v.high else v.low

theorem program_only (p : Program (Fin count)) (m n u : Nat) : first p m n=first p m u := by
  funext t
  unfold first packet frame
  split
  · split <;> rfl
  rfl

private theorem high (u : Option (Order (Fin count))) (j : Nat) :
    (header u j).high=decide (j=0) := by
  cases u <;> by_cases h : j=0 <;> by_cases l : j=1 <;> simp [header,h,l,blank]

private theorem low (u : Option (Order (Fin count))) (j : Nat) :
    (header u j).low=false := by
  cases u <;> by_cases h : j=0 <;> by_cases l : j=1 <;> simp [header,h,l,blank]

theorem operand_only (p q : Program (Fin count)) (m n : Nat) : second p m n=second q m n := by
  funext t
  unfold second packet frame
  split
  · split
    · simp only [high,low]
    rfl
  rfl

def board (p : Program (Fin count)) (m n w : Nat) : Job where
  b := first p m n
  c := second p m n
  bound := 2*length count m
  word := w
  stopB i h := by simp [first,packet,show ¬i/2<length count m by omega,blank]
  stopC i h := by simp [second,packet,show ¬i/2<length count m by omega,blank]

structure Ready (p : Program (Fin count)) (m n : Nat) (z : Row) : Prop where
  row : Fits z (first p m n) (second p m n)
  fit : n≤m

def base (count m t : Nat) := period count m*t
def head (m t : Nat) (q : Fin count) := base count m t+(count+2)*q.val
def slot (count m t : Nat) (back : Bool) (j : Nat) :=
  base count m t+(headers count+(if back then width m else 0)+j)
def tick (count m t : Nat) (back : Bool) (j : Nat) := 128*slot count m t back j

theorem frame_at (p : Program (Fin count)) (n : Nat) (h : t<horizon count m)
    (l : j<period count m) : packet p m n (base count m t+j)=frame p m n j := by
  have g := Nat.mul_le_mul_left (period count m) (show t+1≤horizon count m from h)
  rw [Nat.mul_succ] at g
  rw [packet,base,if_pos (by unfold length;omega),Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem header_at (p : Program (Fin count)) (n : Nat) (q : Fin count) (h : t<horizon count m)
    (l : j<count+2) : packet p m n (head m t q+j)=header (p q) j := by
  have g := Nat.mul_le_mul_left (count+2) (show q.val+1≤count from q.isLt)
  rw [Nat.mul_succ] at g
  rw [head,Nat.add_assoc,frame_at p n h (by unfold period headers;omega),frame]
  simp [Nat.mul_add_div (show 0<count+2 by omega),Nat.div_eq_of_lt l,Nat.mul_add_mod,
    Nat.mod_eq_of_lt l]

theorem data_at (p : Program (Fin count)) (n : Nat) (h : t<horizon count m)
    (back : Bool) (l : j<width m) :
    packet p m n (slot count m t back j)=data m n j := by
  rw [slot,frame_at p n h (by unfold period;split <;> omega),frame]
  rw [dif_neg (by
    rw [Nat.not_lt,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
    unfold headers;omega)]
  cases back
  · simp [show headers count+j-headers count=j by omega,Nat.mod_eq_of_lt l]
  simp [show headers count+width m+j-headers count=width m+j by omega,
    Nat.add_mod,Nat.mod_eq_of_lt l]

theorem bits (p : Program (Fin count)) (m n j : Nat) :
    first p m n (2*j)=(packet p m n j).first ∧
    first p m n (2*j+1)=(packet p m n j).second ∧
    second p m n (2*j)=(packet p m n j).high ∧
    second p m n (2*j+1)=(packet p m n j).low := by
  simp [first,second,show 2*j/2=j by omega,show (2*j+1)/2=j by omega]

theorem Ready.tap (b : Ready p m n z) (j : Nat) :
    run z (128*j+58) 1=(packet p m n j).first ∧
    run z (128*j+122) 1=(packet p m n j).second := by
  rw [show 128*j+58=64*(2*j)+58 by omega,show 128*j+122=64*(2*j+1)+58 by omega,
    Route.first b.row,Route.first b.row]
  exact ⟨(bits p m n j).1,(bits p m n j).2.1⟩

theorem Ready.pulse (b : Ready p m n z) (j : Nat) :
    Halve.alarm.fires (run z (128*j+59)) ↔
      (packet p m n j).first=true ∧ (packet p m n j).high=true ∧
      (packet p m n j).second=false ∧ (packet p m n j).low=false := by
  rw [Halve.alarm,b.row.event]
  obtain ⟨f,g,u,v⟩ := bits p m n j
  rw [← f,← g,← u,← v]
  constructor
  · rintro ⟨i,e,h⟩
    rw [show i=2*j by omega] at h
    exact h
  exact fun h => ⟨2*j,by omega,h⟩

theorem Ready.read (b : Ready p m n z) (h : t<horizon count m) (back : Bool)
    (l : j<width m) :
    Scale.Stripes.positive (run z (tick count m t back j))=decide (j<size m n) := by
  let i := slot count m t back j
  have y := Route.raw (Fits.after b.row (2*i))
  obtain ⟨f,g,u,v⟩ := bits p m n i
  have a : packet p m n i=data m n j := data_at _ _ h back l
  rw [Scale.Stripes.positive,show tick count m t back j=64*(2*i) by unfold tick i;omega,
    y.1,y.2.2.1,y.2.2.2.1]
  simp only [drop,Nat.add_zero,f,g,u,v,a,data]
  cases ruler m j <;> cases decide (j≤size m n) <;> cases decide (j<size m n) <;> rfl

end Rule30.Two.Mix
