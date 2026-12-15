import Rule30.DoubleTapeStationCompass

/-! A copied guarded bit in a 305-cell packet can enter either
stationary marker phase. The live site −7 selects the input polarity.
Both possible high phases of the packet use the same controller. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
open Ruler Receiver.Wave.Dispatch Routing.Op
open Rule30.Plan.Packed (pack pack_bit)
set_option Elab.async false
set_option exponentiation.threshold 512

def word (p : Bool) := if p then 563 else 531
def feed (p : Bool) (target : Row) : Row := fun i =>
  if i< -12 then base target (i+5) else (word p).testBit (i+12).toNat
def act (p q : Bool) := !(p ^^ q)
def cost (p q : Bool) := if p then if q then 72 else 103 else if q then 103 else 62
def landing (p q : Bool) := if p then if q then 218 else 180 else if q then 180 else 227
def steps (p q : Bool) := if p then if q then 23 else 20 else if q then 20 else 24
def Hit (x y : Row) (p q u : Bool) :=
  LeftEq x (feed p y) ∧ Fits x 0 305 (packet q u)

variable {x y : Row} {p q u : Bool}

theorem Hit.read (h : Hit x y p q u) : x (-7)=p ∧ x 0=q := by
  have e := h.2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,(Receiver.Wave.Dispatch.pattern q u).1] at e
  refine ⟨?_,e⟩
  rw [h.1 _ (by decide),feed,if_neg (by decide)]
  cases p <;> decide

theorem Hit.plain (h : Hit x y p q u) (i : Int) (lo : -308≤i) (hi : i< -12) :
    x i=stock 0 i := by
  rw [h.1 _ (by omega),feed,if_pos hi,base.stock _ _ (by omega) (by omega)]
  congr 1
  omega

theorem Hit.low (h : Hit x y p q u) (j : Int) (hi : j< -12) : shield x j=stock 0 j := by
  rw [shield]
  split
  · rfl
  exact h.plain _ (by omega) hi

private def pins (p q u : Bool) :=
  (pack (fun i => stock 0 (-308+i)) 296 ||| (word p <<< 296)) ||| (packet q u <<< 308)

private theorem packSmall (p : Bool) :
    pack (fun i => stock 0 (-308+i)) 296 < 2^296 ∧
    (pack (fun i => stock 0 (-308+i)) 296 ||| (word p <<< 296))<2^308 := by
  decide +revert +kernel

private theorem placed (h : Hit x y p q u) :
    Fits (shield x) (-308) 613 (pins p q u) := by
  have f : Fits (shield x) (-308) 296 (pack (fun i => stock 0 (-308+i)) 296) := by
    intro i hi
    rw [pack_bit,decide_eq_true hi,Bool.true_and,h.low _ (by omega)]
  have a : Fits (shield x) (-308+↑(296:Nat)) 12 (word p) := by
    intro i hi
    rw [shield,if_neg (by omega),h.1 _ (by omega),feed,if_neg (by omega),
      show (-308+↑(296:Nat)+↑i+12:Int).toNat=i by omega]
  have b : Fits (shield x) (-308+↑(308:Nat)) 305 (packet q u) := by
    intro i hi
    rw [shield,if_neg (by omega),show (-308+↑(308:Nat):Int)=0 by decide,h.2 i hi]
  exact (f.join a (packSmall p).1).join b (packSmall p).2

private theorem parameters (p q : Bool) :
    cost p q≤103 ∧ (95+(-308+(landing p q:Int))+11*cost p q)%101=90 ∧
    cost p q+10*steps p q=(if act p q then 302 else 303) ∧
    -308+(landing p q:Int)-9*steps p q=(if act p q then -297 else -308) := by
  decide +revert +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem table (p q u : Bool) :
    let v := pins p q u
    let t := cost p q
    let b := landing p q
    let w := evolve v t
    b+5≤Quick.clear v 613 t ∧
    LowEq w (pack (fun i => stock t (-308+i)) b) b ∧
    LowEq (w >>> b) 17 5 := by decide +revert +kernel

theorem Hit.first (h : Hit x y p q u) :
    Lane .right (frame (shield x) (cost p q)) (cost p q) (-308+landing p q) ∧
    Clean (shield x) 0 (cost p q) (-308) := by
  obtain ⟨bound,align,et,eb⟩ := parameters p q
  have low (v : Nat) (lt : v≤cost p q) (j : Int) (hi : j< -308+2) :
      frame (shield x) v j=stock v j := by
    rw [←Nat.zero_add v,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => h.low _ (by omega))
  obtain ⟨wide,before,head⟩ := table p q u
  have f := Quick.reveal (placed h) (cost p q)
  refine ⟨⟨align,Stride.head ?_,?_⟩,?_⟩
  · intro i hi
    have e := head.read i hi
    rw [Nat.testBit_shiftRight] at e
    rw [show (-308:Int)+↑(landing p q)+↑i= -308+↑(landing p q+i:Nat) by omega]
    exact (f _ (by omega)).trans e
  · intro i hi
    rw [Bool.false_and,Bool.xor_false]
    by_cases lo : i< -308
    · exact low _ (Nat.le_refl _) _ (by omega)
    have e := (f (i+308).toNat (by omega)).trans (before.read _ (by omega))
    rwa [pack_bit,decide_eq_true (by omega),Bool.true_and,
      show (-308:Int)+↑(i+308).toNat=i by omega] at e
  intro v hv i hi
  rw [Nat.zero_add]
  exact low _ (by omega) i hi

theorem Hit.arrive (h : Hit x y p q u) : Arrival x (act p q) := by
  obtain ⟨_,_,et,eb⟩ := parameters p q
  exact Arrival.ofTravel h.first.1 h.first.2 et eb

theorem Hit.prefix (h : Hit x y p q u) (t : Nat) (lt : t≤151)
    (j : Int) (lo : -308≤j) (hi : j< -299) : frame x t j=stock t j := by
  rw [shield.high x t j lo]
  by_cases early : t<cost p q
  · have bound : cost p q≤103 := (parameters p q).1
    rw [←Nat.zero_add t,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => h.low _ (by omega))
  have room : 180≤landing p q := by cases p <;> cases q <;> decide
  have e := (h.first.1.right 16).2 (t-cost p q) (by omega) j (by omega)
  rwa [←add,show cost p q+(t-cost p q)=t by omega] at e

private theorem exceptional (p q u : Bool) :
    189<Quick.clear (pins p q u) 613 101 ∧
    (evolve (pins p q u) 101).testBit 189=false := by decide +revert +kernel

theorem Hit.early (h : Hit x y p q u) {t : Nat} (lt : t≤151) :
    ¬alarm.fires (run x t) := by
  intro a
  have d := (alarm.hit.mp a).1
  have gap := prefixGap lt (h.prefix t lt) (by
    intro i lo hi
    rw [d _ lo (by omega),layout,if_pos hi])
  have v : run x t (-18)=true :=
    (d _ (by decide) (by decide)).trans (by decide)
  rcases gap with rfl|rfl
  · rw [run,h.plain _ (by decide) (by decide)] at v
    exact Bool.false_ne_true v
  have e := exceptional p q u
  have eq := (Quick.reveal (placed h) 101 189 e.1).trans e.2
  rw [←shield.high _ _ _ (by decide),frame] at eq
  exact Bool.false_ne_true (eq.symm.trans v)

theorem Hit.send (h : Hit x y p q u) :
    Down (run x 303) y ∧ Mode (run x 303) (act p q) := by
  refine ⟨h.arrive.lower ?_,h.arrive.next⟩
  intro i hi
  rw [shift,h.1 _ (by omega),feed,if_pos (by omega),show i+ -5+5=i by omega]

def edit (x : Row) (v : Bool) : Row := fun i => if i= -7 then v else x i

theorem Hit.edit (h : Hit x y p q u) (v : Bool) : Hit (Port.edit x v) y v q u := by
  constructor
  · intro i hi
    rw [Port.edit]
    by_cases eq : i= -7
    · rw [if_pos eq,eq,feed,if_neg (by decide)]
      cases v <;> decide
    rw [if_neg eq,h.1 i hi,feed,feed]
    split
    · rfl
    have e (i : Fin 12) (p v : Bool) : i.val≠5 → (word p).testBit i.val=(word v).testBit i.val :=
      by decide +revert +kernel
    exact e ⟨(i+12).toNat,by omega⟩ _ _ (by dsimp only;omega)
  intro i hi
  rw [Port.edit,if_neg (by omega),h.2 i hi]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
