import Rule30.DoubleTapeStationSwitch

/-! Read a complete unmodified Compass record in four ticks.
After a geometric wait, read the residual marker in three ticks.
In either case a common lower input sends a raw zero flag plus
guard to the recurring stationary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Tap
open Ruler Routing.Op Two.Feedback.Five Receiver.Wave.Dispatch
set_option Elab.async false

def duration (east : Bool) := if east then 3 else 4
def size (east q : Bool) := if east && q then 5 else 9
def word (east q : Bool) :=
  if east then if q then 17 else 185 else if q then 317 else 469
def shell (east q : Bool) : Class := ⟨1+size east q,1,word east q <<< 1⟩
def edge (east : Bool) := if east then 14 else 102
def Input (x : Row) (east q : Bool) := Fits x 0 (size east q) (word east q)
def plain (east : Bool) : Row := fun i => if i<0 then false else (word east true).testBit i.toNat
def load (east : Bool) (y : Row) := FromRay.install (plain east) (-1) (duration east) y

variable {x y : Row} {b q : Bool} {n c : Nat}

private theorem window (b q : Bool) (k : Fin ((shell b q).count*2^4)) :
    let v := (shell b q).extend k
    (∀ t : Fin 4, t.val<duration b →
      2≤Quick.clear v ((shell b q).width+4) t.val ∧
      LowEq (evolve v t.val) (edge b >>> (2*t.val)) 2) ∧
    2≤Quick.clear v ((shell b q).width+4) (duration b) ∧
      LowEq (evolve v (duration b)) (q.toNat+2) 2 := by decide +revert +kernel

theorem Input.guarded (h : Input x b q) (lo : x (-1)=false) : Guard (shell b q) x (-1) := by
  have f : Fits x (-1) 1 0 := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,lo]
    rfl
  refine ⟨0,by change 0<1;decide,?_⟩
  have e (b q : Bool) : (shell b q).word 0=0 ||| (word b q <<< 1) := by
    decide +revert +kernel
  rw [e]
  exact f.join h (by decide)

theorem Input.early (h : Input x b q) (lo : x (-1)=false) (t : Nat) (lt : t<duration b) :
    Fits (frame x t) (-1) 2 (edge b >>> (2*t)) := by
  obtain ⟨k,f⟩ := (h.guarded lo).extend 4
  obtain ⟨a,e⟩ := (window b q k).1 ⟨t,by unfold duration at lt;split at lt <;> omega⟩ lt
  dsimp only at a e
  intro i hi
  exact (Quick.reveal f _ i (by omega)).trans (e.read i hi)

theorem Input.read (h : Input x b q) (lo : x (-1)=false) :
    frame x (duration b) (-1)=q ∧ frame x (duration b) 0=true := by
  obtain ⟨k,f⟩ := (h.guarded lo).extend 4
  obtain ⟨a,e⟩ := (window b q k).2
  have u (i : Nat) (hi : i<2) :=
    (Quick.reveal f (duration b) i (by omega)).trans (e.read i hi)
  have g (q : Bool) : (q.toNat+2).testBit 0=q ∧ (q.toNat+2).testBit 1=true := by
    decide +revert +kernel
  exact ⟨(u 0 (by decide)).trans (g q).1,(u 1 (by decide)).trans (g q).2⟩

theorem Input.send (h : Input x b q) (l : LeftEq x (load b y)) :
    LeftEq (Coupled.point x (-1) (duration b)) y ∧
    frame x (duration b) (-1)=q ∧ frame x (duration b) 0=true := by
  have lo : load b y (-1)=false :=
    (FromRay.high (plain b) (-1) (duration b) y _ (by decide)).trans rfl
  have eq := (l _ (by decide)).trans lo
  refine ⟨?_,h.read eq⟩
  have f : Input (load b y) b true := by
    intro i _
    rw [load,FromRay.high _ _ _ _ _ (by omega),plain,if_neg (by omega),Int.zero_add,
      show (↑i:Int).toNat=i by omega]
  have e (t : Nat) (lt : t<duration b) (j : Int) (low : -1≤j) (hi : j< -1+2) :
      frame x t j=frame (load b y) t j := by
    have a := h.early eq t lt (j+1).toNat (by omega)
    have r := f.early lo t lt (j+1).toNat (by omega)
    rw [show j= -1+↑(j+1).toNat by omega]
    exact a.trans r.symm
  intro j hi
  rw [Coupled.point,shift,Stride.clear (fun i u => l i (by omega)) e _ (Nat.le_refl _)
    _ (by omega),load,FromRay.low _ _ _ _ _ (by omega),Int.add_sub_cancel]

theorem input (h : Record c x) : Input x false (decide (c=0)) := by
  by_cases z : c=0
  · subst c
    rw [decide_eq_true rfl]
    intro i hi
    change i<9 at hi
    have e : Head .left x 0 := h.2
    have r (i : Fin 9) : Form.left.word.testBit i.val=(word false true).testBit i.val :=
      by decide +revert +kernel
    exact (e.1 _ (by change _<25;omega)).trans (r ⟨i,hi⟩)
  rw [decide_eq_false z]
  intro i hi
  change i<9 at hi
  have r (i : Fin 9) : stock 0 (0+i.val)=(word false false).testBit i.val :=
    by decide +revert +kernel
  exact (h.1 _ (by omega) (by unfold gap;rw [if_neg z];omega)).trans (r ⟨i,hi⟩)

theorem east (h : Signal x true q) : Input (shift x (-5)) true (!q) := by
  intro i hi
  rw [shift,Int.zero_add,Int.add_comm]
  have f (q : Bool) (i : Fin 9) : i.val<size true (!q) →
      i.val<width true q ∧ (payload true q).testBit i.val=(word true (!q)).testBit i.val :=
    by decide +revert +kernel
  have l : size true (!q)≤9 := by cases q <;> decide
  obtain ⟨a,e⟩ := f q ⟨i,by omega⟩ hi
  exact (h _ a).trans e


def eastPad (n : Nat) (y : Row) :=
  FromRay.install (shift (stock 0) (-5)) 0 (2020*n) (load true y)
def prepared (x : Row) (n : Nat) (y : Row) : Row := fun j =>
  if j<0 then eastPad n y j else shift (full false x) (-5) j

theorem prepared.upper (x : Row) (n : Nat) (y : Row) (t : Nat) (j : Int) (lo : 0≤j) :
    frame (prepared x n y) t j=frame (full false x) t (j+ -5) := by
  rw [Ruler.same (x:=prepared x n y) (y:=shift (full false x) (-5))
    (fun i hi => if_neg (by omega : ¬i<0)) _ _ lo,move,shift]

theorem prepared.input (h : Record c x) (pos : 0<n) (ge : 9*n≤c) :
    Input (frame (prepared x n y) (2020*n)) true (decide (9*n=c)) := by
  have e := east (launch.signal high h (by omega) ge)
  rw [show (!decide (9*n<c))=decide (9*n=c) by
    rw [Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq];omega] at e
  intro i hi
  rw [prepared.upper _ _ _ _ _ (by omega),←e _ hi,shift,launch.same _ _ _ _ _ (by omega)]

theorem prepared.low (h : Record c x) (pos : 0<n) (ge : 9*n≤c) :
    LeftEq (frame (prepared x n y) (2020*n)) (load true y) := by
  have lane := h.noKick
  rw [form,gap,if_neg (by omega),if_neg (by omega)] at lane
  have border (t : Nat) (lt : t<2020*n) (j : Int) (lo : 0≤j) (hi : j<0+2) :
      frame (prepared x n y) t j=frame (eastPad n y) t j := by
    have u := (lane.right (202*n)).2 t (by omega) (j+ -5) (by omega)
    rw [prepared.upper _ _ _ _ _ lo,eastPad,Ruler.same (FromRay.high _ _ _ _) _ _ lo,
      move,shift,phase]
    exact u
  intro i hi
  rw [Stride.clear (x:=prepared x n y) (fun _ a => if_pos a) border _ (Nat.le_refl _) i hi,
    eastPad,FromRay.low _ _ _ _ _ hi,Int.sub_zero]

def source (x : Row) (n : Nat) (y : Row) : Row :=
  if n=0 then fun j => if j<0 then load false y j else x j else prepared x n y
def time (n : Nat) := if n=0 then 4 else 2020*n+3

theorem source.original (x : Row) (n : Nat) (y : Row) (j : Int) (lo : 0≤j) :
    source x n y (if n=0 then j else j+5)=x j := by
  by_cases e : n=0
  · rw [source,if_pos e,if_pos e,if_neg (by omega)]
  rw [source,if_neg e,if_neg e,prepared,if_neg (by omega),shift,
    show j+5+ -5=j by omega,full,if_neg (by omega)]

theorem source.common (x z : Row) (n : Nat) (y : Row) : LeftEq (source x n y) (source z n y) := by
  intro i hi
  by_cases e : n=0 <;> simp only [source,e,↓reduceIte,prepared,hi]

theorem source.send (h : Record c x) (ge : 9*n≤c) :
    LeftEq (Coupled.point (source x n y) (-1) (time n)) y ∧
    frame (source x n y) (time n) (-1)=decide (9*n=c) ∧
    frame (source x n y) (time n) 0=true := by
  by_cases e : n=0
  · subst n
    have f : Input (source x 0 y) false (decide (c=0)) := by
      intro i hi
      rw [source,if_pos rfl,if_neg (by omega)]
      exact input h _ hi
    rw [show decide (9*0=c)=decide (c=0) by apply decide_eq_decide.mpr;omega]
    exact f.send (fun _ hi => if_pos hi)
  have f := (prepared.input (y:=y) h (by omega) ge).send (prepared.low h (by omega) ge)
  rw [source,if_neg e,time,if_neg e,Coupled.point,add]
  exact f

def program (x : Row) (n d : Nat) (p : Bool) :=
  Coupled.station (source x n (Coupled.supply d p)) (-1) (time n) d

theorem terminal (h : Record c x) (ge : 9*n≤c) (d : Nat) (p : Bool) (wide : d=83 ∨ 608≤d) :
    Coupled.Terminal (program x n d p) (time n) d p (decide (9*n=c)) := by
  obtain ⟨l,e,g⟩ := source.send (y:=Coupled.supply d p) h ge
  exact Coupled.Terminal.ofPoint l g e wide

theorem pulse (h : Record c x) (ge : 9*n≤c) (t : Nat) :
    alarm.fires (run (program x n (Port.depth (time n)) false) t) ↔
      9*n=c ∧ ∃ i, t=time n+Port.wait (Port.depth (time n))+606*i := by
  have f := terminal h ge (Port.depth (time n)) false (Or.inr (by unfold Port.depth;omega))
  rw [f.clock (Nat.le_refl _)]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Tap
