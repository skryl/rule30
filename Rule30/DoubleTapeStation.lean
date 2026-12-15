import Rule30.DoubleTapeStridePair

/-! A stationary register encoded by two different phases of the
east marker. Site −2 is the state and site −22 the incoming command.
A single 303-tick collision updates the state by NAND. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false

def command (p : Bool) := if p then 73499 else 73498
def span (q : Bool) := if q then 15 else 5
def marker (q : Bool) := if q then 27321 else 17
/-- The first contact may admit ordinary stock in place of the later phase. -/
def width (a q : Bool) := if a && q then 18 else span q
def payload (a q : Bool) := if a && q then 146105 else marker q
def Signal (x : Row) (a q : Bool) := Fits x (-5) (width a q) (payload a q)
abbrev Mode (x : Row) (q : Bool) := Signal x false q
def result (p q : Bool) := !(p && q)
def delay (p q : Bool) := if p then if q then 83 else 32 else 2
def start (p q : Bool) : Nat := if p then if q then 198 else 254 else 281
def rounds (p q : Bool) := if p then if q then 22 else 27 else 30

def layout (b p : Bool) : Row := fun i =>
  if i< -22 then stock 0 i else
    (if b && p then 124515 else command p).testBit (i+22).toNat
def card (p : Bool) : Row := fun i =>
  if i< -22 then stock 0 i else (command p).testBit (i+22).toNat
def initial (a p q : Bool) : Row := fun i =>
  if i< -5 then card p i else (payload a q).testBit (i+5).toNat
def shield (x : Row) : Row := fun i => if i< -308 then stock 0 i else x i
def Feed (x : Row) (b p : Bool) :=
  ∀ i : Int, -308≤i → i< -5 → x i=layout b p i
abbrev Drive (x : Row) (p : Bool) := Feed x false p

variable {x : Row} {a b p q : Bool}

theorem Signal.read (h : Signal x a q) : x (-2)=q ∧ x (-1)=true := by
  have f (a q : Bool) : 4<width a q ∧ (payload a q).testBit 3=q ∧ (payload a q).testBit 4=true := by
    decide +revert +kernel
  obtain ⟨pos,a,b⟩ := f a q
  exact ⟨(h 3 (by omega)).trans a,(h 4 pos).trans b⟩

theorem Mode.read (h : Mode x q) : x (-2)=q ∧ x (-1)=true := Signal.read h

theorem Feed.read (h : Feed x b p) : x (-22)=p ∧ x (-21)=true := by
  rw [h (-22) (by decide) (by decide),h (-21) (by decide) (by decide)]
  cases b <;> cases p <;> decide

theorem shield.high (x : Row) (t : Nat) (i : Int) (lo : -308≤i) :
    frame x t i=frame (shield x) t i :=
  same (a:=-308) (fun j hi => (if_neg (by omega)).symm) _ i lo

theorem Feed.pre (d : Feed x b p) (i : Int) (hi : i< -22) : shield x i=stock 0 i := by
  rw [shield]
  split
  · rfl
  rw [d i (by omega) (by omega),layout,if_pos hi]

private def pins (a b p q : Bool) :=
  pack (fun i => if -308+(i:Int)< -5 then layout b p (-308+i)
    else (payload a q).testBit ((-308+(i:Int))+5).toNat) (303+width a q)

private def check (a b p q : Bool) :=
  let v := pins a b p q
  let u := delay p q
  let b := start p q
  let w := evolve v u
  b+5≤Quick.clear v (303+width a q) u ∧
  LowEq w (pack (fun i => stock u (-308+i)) b) b ∧
  LowEq (w >>> b) 17 5

private instance (a b p q : Bool) : Decidable (check a b p q) := by
  unfold check;dsimp only;infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem table (a b p q : Bool) : check a b p q := by decide +revert +kernel

private theorem params (p q : Bool) :
    delay p q≤83 ∧ (95+(-308+(start p q:Int))+11*delay p q)%101=90 ∧
    delay p q+10*rounds p q=(if result p q then 302 else 303) ∧
    -308+(start p q:Int)-9*rounds p q=(if result p q then -297 else -308) := by
  decide +revert +kernel

private theorem placed (d : Feed x b p) (h : Signal x a q) :
    Fits (shield x) (-308) (303+width a q) (pins a b p q) := by
  intro i hi
  rw [pins,pack_bit,decide_eq_true hi,Bool.true_and,shield,if_neg (by omega)]
  split
  · exact d _ (by omega) (by omega)
  have e := h (i-303) (by omega)
  rwa [show (-5:Int)+↑(i-303:Nat)= -308+↑i by omega,
    show i-303=(-308+↑i+5:Int).toNat by omega] at e

theorem Feed.first (d : Feed x b p) (h : Signal x a q) :
    Lane .right (frame (shield x) (delay p q)) (delay p q) (-308+start p q) ∧
    Clean (shield x) 0 (delay p q) (-308) := by
  have bound := (params p q).1
  have low (u : Nat) (lt : u≤delay p q) (j : Int) (hi : j< -308+2) :
      frame (shield x) u j=stock u j := by
    rw [←Nat.zero_add u,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => d.pre _ (by omega))
  obtain ⟨wide,before,head⟩ := table a b p q
  have f := Quick.reveal (placed d h) (delay p q)
  refine ⟨⟨(params p q).2.1,Stride.head ?_,?_⟩,?_⟩
  · intro i hi
    have e := head.read i hi
    rw [Nat.testBit_shiftRight] at e
    rw [show (-308:Int)+↑(start p q)+↑i= -308+↑(start p q+i:Nat) by omega]
    exact (f _ (by omega)).trans e
  · intro i hi
    rw [Bool.false_and,Bool.xor_false]
    by_cases lo : i< -308
    · exact low _ (Nat.le_refl _) _ (by omega)
    have e := (f (i+308).toNat (by omega)).trans (before.read _ (by omega))
    rwa [pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-308:Int)+↑(i+308).toNat=i by omega] at e
  intro u hu i hi
  rw [Nat.zero_add]
  exact low _ (by omega) i hi

def Arrival (x : Row) (v : Bool) :=
    let u := if v then 302 else 303
    let b : Int := if v then -297 else -308
    Lane .right (frame (shield x) u) u b ∧ Clean (shield x) 0 u (-308)

theorem Arrival.ofTravel {u k : Nat} {b : Int} {v : Bool}
    (a : Lane .right (frame (shield x) u) u b) (e : Clean (shield x) 0 u (-308))
    (et : u+10*k=(if v then 302 else 303))
    (eb : b-9*k=(if v then -297 else -308)) : Arrival x v := by
  obtain ⟨w,c⟩ := a.right k
  rw [←add,et,eb] at w
  have late : Clean (frame (shield x) u) (0+u)
      (10*k) (-308) := by
    rw [Nat.zero_add]
    intro u hu j hj
    exact c u hu j (by rw [eb];split <;> omega)
  have all := e.join late (Int.le_refl _)
  rw [et] at all
  exact ⟨w,all⟩

theorem Feed.arrive (d : Feed x b p) (h : Signal x a q) : Arrival x (result p q) :=
  Arrival.ofTravel (d.first h).1 (d.first h).2 (params p q).2.2.1 (params p q).2.2.2

theorem Arrival.border (h : Arrival x q) :
    ∀ t<303, ∀ i : Int, -308≤i → i< -306 → frame x t i=stock t i := by
  intro t lt i lo hi
  rw [shield.high x _ _ lo]
  obtain ⟨a,clean⟩ := h
  by_cases z : t=302 ∧ q=true
  · obtain ⟨rfl,e⟩ := z
    rw [if_pos e,if_pos e] at a
    exact a.early i (by omega)
  have f := clean t (by
    split
    · rename_i g
      have ne : t≠302 := fun eq => z ⟨eq,g⟩
      omega
    exact lt) i (by omega)
  rwa [Nat.zero_add] at f

theorem Feed.border (d : Feed x b p) (h : Signal x a q) :
    ∀ t<303, ∀ i : Int, -308≤i → i< -306 → frame x t i=stock t i :=
  (d.arrive h).border

private theorem one {y : Row} (a : Lane .right y 302 (-297)) :
    Fits (frame y 1) (-308) 15 27321 := by
  have f : Fits y (-308) 16 36174 := by
    intro i hi
    by_cases lt : i<11
    · rw [a.early _ (by omega)]
      have v (i : Fin 11) : stock 302 (-308+i.val)=(36174:Nat).testBit i.val := by
        decide +revert +kernel
      exact v ⟨i,lt⟩
    have v := a.2.1.1 (i-11) (by change _<5;omega)
    have eq (j : Fin 5) : Form.right.word.testBit j.val=(36174:Nat).testBit (j.val+11) := by
      decide +revert +kernel
    have e := v.trans (eq ⟨i-11,by omega⟩)
    dsimp only at e
    rwa [show (-297:Int)+↑(i-11:Nat)= -308+↑i by omega,show i-11+11=i by omega] at e
  intro i hi
  exact (Quick.reveal f 1 i (Nat.lt_of_lt_of_le hi (by decide))).trans
    ((show LowEq (evolve 36174 1) 27321 15 by decide).read _ hi)

theorem Arrival.next (h : Arrival x q) : Mode (run x 303) q := by
  have v : Fits (frame (shield x) 303) (-308) (span q) (marker q) := by
    have e := h.1
    cases q
    · exact e.2.1.1
    rw [show 303=302+1 by decide,add]
    exact one e
  intro i hi
  have e := v i hi
  rwa [←shield.high _ _ _ (by omega),frame,show (-308:Int)+↑i+↑(303:Nat)= -5+↑i by omega] at e

theorem Feed.next (d : Feed x b p) (h : Signal x a q) : Mode (run x 303) (result p q) :=
  (d.arrive h).next

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
