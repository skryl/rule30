import Rule30.CompassGrowthCounterScaleClock

/-!
The outgoing marker changes two sites. The direction changes at
the next tick. The new auxiliary value selects the correction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame)
open Stop (odd Live)
open Stop.Wave (tip)

def ray (m : Nat) := (sheet m).ray 0
def aux (m : Nat) := (sheet m).aux 0
def written (z : Row) (m : Nat) := frame z 1 (ray m)
def done (z : Row) (m : Nat) := z (ray m) ^^ written z m
def choose (z : Row) (m : Nat) := !frame z (lag m) (aux m)

theorem freely (q : Track) (y s : Nat) (l : q.start 0≤s) (u : s≤q.finish 0) :
    Live q (Stop.row q y (.move 0 true s)) true s := by
  by_cases b : odd y=true
  · cases y with
    | zero => contradiction
    | succ k =>
      have a : Stop.Valid q k (.move 0 true s) := by
        refine ⟨l,u,fun e => ?_⟩
        rw [Stop.odd_succ,e] at b
        contradiction
      have g := Stop.Wave.shifted q k (.move 0 true s)
      have r : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
      exact (Stop.gate q k a).transfer (fun i hi => g.2 i (by omega))
  exact Stop.gate q y ⟨l,u,fun e => False.elim (b e)⟩

theorem outward {m k : Nat} (h : Valid (.out m k)) :
    let q := sheet m
    let p := Place.out m k
    Live q (row p) false (age p) ∧
      Pulse.Path (row p) (aux m) (q.d.tip (age p)) true ∧
      row p (aux m)=odd m := by
  let q := sheet m
  let p := Place.out m k
  let y := 3*m-2
  have b : 0<m := h.1
  have e : Stop.launch (y+1) 0 false=6*m := by simp [Stop.launch,y];omega
  have v : Stop.Valid q (y+1) (.move 0 false (age p)) :=
    ⟨(window h).1,(window h).2.1,fun _ => ⟨rfl,rfl⟩⟩
  have g := Stop.Wave.passing q y v
  have t : Stop.Wave.later q y (.move 0 false (age p))=row p := by
    rw [Stop.Wave.later,Stop.row,Stop.time,e,Nat.mul_comm]
    rfl
  have a : odd y=odd m := decide_eq_decide.mpr (by unfold y;omega)
  rw [t,a] at g
  exact g

theorem live {p : Place} (h : Valid p) :
    Live (sheet p.mass) (row p) p.side (age p) := by
  cases p with
  | out m k => exact (outward h).1
  | back m v =>
    let q := sheet m
    let p := Place.back m v
    let y := 3*m-2
    have b : 0<m := h.1
    have e : Stop.launch y 0 true=6*m-1 := by simp [Stop.launch,y];omega
    have g := freely q y (age p) (window h).1 (window h).2.1
    have t : Stop.row q y (.move 0 true (age p))=row p := by
      rw [Stop.row,Stop.time,e,Nat.mul_comm]
      rfl
    rw [t] at g
    exact g

theorem trigger {p : Place} (h : Valid p) :
    let z := row p
    let m := p.mass
    z (ray m)=p.side ∧ z (ray m+2)=decide (p.left=0) ∧
      written z m=(p.side ^^ z (ray m+2)) ∧ done z m=decide (p.left=0) := by
  obtain ⟨_,b,f,w⟩ := live h
  have a : row p (ray p.mass+2)=decide (p.left=0) :=
    f.trans (decide_eq_decide.mpr (window h).2.2.2)
  refine ⟨b,a,w,?_⟩
  dsimp only
  rw [done,written,ray,w,b,←a,ray]
  simp

theorem decision {m : Nat} (h : 0<m) :
    let z := row (test m)
    let r := ray m
    let a := aux m
    z r=false ∧ z (r+2)=true ∧ written z m=true ∧
      z a=odd m ∧ frame z (lag m) a=(!odd m) ∧ choose z m=odd m := by
  have v : Valid (test m) := ⟨h,Nat.le_refl _⟩
  have e : age (test m)=finish m := by simp [test,age,Place.mass,Place.left]
  obtain ⟨_,p,b⟩ := outward v
  change Pulse.Path (row (test m)) (aux m) ((sheet m).d.tip (age (test m))) true at p
  rw [e] at p
  change row (test m) (aux m)=odd m at b
  have a : frame (row (test m)) (lag m) (aux m)=(!odd m) := by
    have g : Pulse.travel (aux m) ((sheet m).d.tip (finish m))=lag m :=
      (Stop.Wave.delivered _ 0).1
    rw [←g,p.send,b,Bool.xor_true]
  obtain ⟨u,f,c,_⟩ := trigger v
  have y : row (test m) (ray m+2)=true := f.trans (by simp [test,Place.left])
  refine ⟨u,y,?_,b,a,?_⟩
  · change written (row (test m)) m=true
    exact c.trans (by change (false ^^ row (test m) (ray m+2))=true;rw [y];rfl)
  dsimp only
  rw [choose,a,Bool.not_not]

def erased (m : Nat) :=
  Pulse.Socket.replace (row (test m)) (tip (sheet m)) false

theorem cancelled {m : Nat} (h : 0<m) :
    let z := erased m
    z (ray m+2)=false ∧ written z m=false ∧
      choose z m=(!choose (row (test m)) m) := by
  let q := sheet m
  let r := ray m
  let z := row (test m)
  let u := erased m
  have v : Valid (test m) := ⟨h,Nat.le_refl _⟩
  have e : age (test m)=finish m := by simp [test,age,Place.mass,Place.left]
  obtain ⟨g,p,_⟩ := outward v
  change Pulse.Path z (aux m) (q.d.tip (age (test m))) true at p
  rw [e] at p
  have a : tip q=r+1 ∨ tip q=r+2 := (q.d.tape.deeper 0).positions
  have f : u (r+2)=false := by
    change Pulse.Socket.replace z (tip q) false (r+2)=_
    rw [Pulse.Socket.replace,if_pos (by omega)]
  have b : u r=false := by
    change Pulse.Socket.replace z (tip q) false r=_
    rw [Pulse.Socket.replace,if_neg (by omega)]
    exact g.2.1
  have c : u (r+1)=false := by
    change Pulse.Socket.replace z (tip q) false (r+1)=_
    rw [Pulse.Socket.replace]
    split
    · rfl
    have o : Pulse.Path z r (tip q) true := by
      change Live q z false (age (test m)) at g
      rw [e] at g
      exact g.1
    exact o.gap _ (by omega) (by omega)
  refine ⟨f,?_,?_⟩
  · change frame u (0+1) r=false
    rw [Pulse.update,Ruler.origin,b,c,f]
    rfl
  have d : Pulse.travel (aux m) (q.d.tip (finish m))=lag m := (Stop.Wave.delivered _ 0).1
  have k := p.diagnostic
  rw [d] at k
  exact congrArg Bool.not k

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
