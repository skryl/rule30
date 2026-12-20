import Rule30.TrackSpoolSpindleAxleDialLayout

/-!
An unbounded controller tape on one row. A periodic instruction stream
after a finite prefix gives an actual periodic western tail. The layout
uses a single literal record at each site and no forecast of its input.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream
open Bank (Entry Boot eval)
open Ruler (frame)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

abbrev Schedule := Nat → Entry
def take (f : Schedule) (n : Nat) := (List.range n).map f
def value (f : Schedule) (b : Bool) (n : Nat) := eval (take f n) b
def index (T : Nat) (i : Int) := (register T-i-1).toNat/2644
def tape (f : Schedule) (T : Nat) (i : Int) :=
  let k := index T i
  initial 0 (command (f k)) (i-atRecord T k)
def row (x : Row) (T : Nat) (f : Schedule) : Row := fun i =>
  if i<register T then tape f T i else plant x T [] i

variable {T k n L : Nat} {x : Row} {f : Schedule} {b : Bool}

theorem sizeTake (f : Schedule) (i : Nat) : (take f i).length=i := by simp [take]

theorem stepTake (f : Schedule) (i : Nat) : take f (i+1)=take f i++[f i] := by
  simp [take,List.range_succ]

theorem step (f : Schedule) (b : Bool) (i : Nat) :
    value f b (i+1)=Bank.act (f i) (value f b i) := by
  rw [value,stepTake,Bank.append]
  rfl

theorem split (f : Schedule) (h : k<n) : ∃r,take f n=take f k++f k::r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stepTake]
    by_cases z : k=n
    · subst k; exact ⟨[],rfl⟩
    obtain ⟨r,l⟩ := ih (by omega)
    exact ⟨r++[f n],by rw [l,List.append_assoc,List.cons_append]⟩

theorem prior (p v w : Program) (j y i : Int) (m : j-↑(cells p)≤i) (l : i<j) :
    initial j (p++v) i=initial y (p++w) (i-j+y) := by
  induction p generalizing j y with
  | nil => rw [cells] at m;omega
  | cons c p ih =>
    rw [cells] at m
    simp only [List.cons_append,initial]
    by_cases z : i<j-↑(size c)
    · rw [if_pos z,if_pos (by omega),
        show i-j+y=i-(j-↑(size c))+(y-↑(size c)) by omega]
      exact ih _ _ (by omega) z
    rw [if_neg z,if_neg (by omega),
      show i-j+y-(y-↑(size c))=i-(j-↑(size c)) by omega]

theorem later (p v : Program) (j i : Int) (l : i<j-↑(cells p)) :
    initial j (p++v) i=initial (j-↑(cells p)) v i := by
  induction p generalizing j with
  | nil => simp [cells]
  | cons c p ih =>
    rw [cells] at l ⊢
    simp only [List.cons_append,initial]
    rw [if_pos (by omega),ih _ (by omega),
      show j-↑(size c)-↑(cells p)=j-↑(size c+cells p:Nat) by omega]

theorem boundaries (T : Nat) (i : Int) (z : i<register T) :
    atRecord T (index T i)-2644≤i ∧ i<atRecord T (index T i) := by
  unfold atRecord line index width;omega

theorem slotData (x : Row) (T : Nat) (f : Schedule) {i : Int}
    (a : atRecord T n≤i) (z : i<register T) :
    plant x T (take f n) i=tape f T i := by
  let k := index T i
  have l : k<n := by unfold k index;unfold atRecord line width at a;omega
  obtain ⟨r,u⟩ := split f l
  let p := lead++code (take f k)
  let v := code r++exit
  have g : script (take f n)=p++(command (f k)++v) := by
    rw [u]
    simp only [script,code,List.flatMap_append,List.flatMap_cons,p,v,List.append_assoc]
  have e : port T-↑(cells p)=atRecord T k := by
    rw [show p=lead++code (take f k) by rfl,(plus _ _ 0).1,cost,sizeTake,
      show cells lead=652 by rfl]
    unfold atRecord line register port Bank.register Bank.start
    omega
  have m : i<port T := by unfold port;unfold register Bank.register Bank.start at z;omega
  have h := boundaries T i z
  rw [plant,if_pos m,g,later p _ _ _ (by rw [e];exact h.2),e]
  have t := prior (command (f k)) v [] (atRecord T k) 0 i
    (by rw [(operation (f k)).1];exact h.1) h.2
  rw [List.append_nil,Int.add_zero] at t
  exact t

theorem covers (x : Row) (T : Nat) (f : Schedule) (n : Nat) :
    Agree (row x T f) (plant x T (take f n)) (atRecord T n) := by
  intro i a
  rw [row]
  split
  next z => exact (slotData _ _ _ a z).symm
  next z =>
    rw [plant,plant]
    split
    next l =>
      have t := prior lead (code []++exit) (code (take f n)++exit) (port T) (port T) i
        (by rw [show cells lead=652 by rfl];unfold port;unfold register Bank.register Bank.start at z;omega) l
      rw [show i-port T+port T=i by omega] at t
      exact t
    rfl

theorem periodic (g : ∀i,k≤i → f (i+n)=f i) (x : Row) (T : Nat) (i : Int)
    (l : i<atRecord T k) : row x T f (i-↑(width n))=row x T f i := by
  have z : i<register T := by unfold atRecord line at l;omega
  have a : k≤index T i := by unfold atRecord line width at l;unfold index;omega
  have e : index T (i-↑(width n))=index T i+n := by unfold index width;omega
  rw [row,row,if_pos z,if_pos (by omega)]
  simp only [tape,e,g _ a]
  rw [show i-↑(width n)-atRecord T (index T i+n)=i-atRecord T (index T i) by
    unfold atRecord line width;omega]

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream
