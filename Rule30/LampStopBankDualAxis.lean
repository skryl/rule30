import Rule30.LampStopBankDualSingle

/-!
Two arbitrary consecutive instructions need no duplicated banks.
The first array stores only the selected counter, the second
array only its complement. Each is an arbitrary interleaved bitmap
of active and inert positions. Their lengths need not agree.
-/
namespace Rule30.LampStop.Bank.Dual.Axis
open TrackSpool
open TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2100000

def cells (d : Bool) (u : List Bool) : Twin.Bank := u.map fun b => if b then some d else none

theorem length (d : Bool) (u : List Bool) : (cells d u).length=u.length := List.length_map _

theorem exact_size (d e : Bool) (u : List Bool) :
    Twin.size e (cells d u)=if d=e then u.count true else 0 := by
  induction u with
  | nil => simp [cells,Twin.size]
  | cons b u ih =>
    rw [cells,List.map_cons,Twin.size_cons,←cells,ih]
    cases b <;> cases d <;> cases e <;> simp [Twin.hit,List.count_cons]

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  (q : Fin n) (u v : List Bool)

def selected (q : Fin n) := Twin.axis (p q)
def Fit := u.count true=2^Twin.value s (selected p s.pc) ∧
  v.count true=2^Twin.value s (!selected p s.pc)
def count := 2*u.length+1+v.length
def board := Dual.board p q (cells (selected p q) u) (cells (!selected p q) v)
def Ready (x : Row) := ∀i<cut (count u v),x i=board p q u v i

theorem installed : Ready p q u v (board p q u v) := fun _ _ => rfl

theorem size : Dual.count (cells (selected p q) u) (cells (!selected p q) v)=count u v := by
  simp only [Dual.count,count,length]

theorem exterior :
    (∃i,HiddenTile.Restart.Past (board p q u v) i) ∧
    ∀i,cut (count u v)≤i → board p q u v i=false := by
  rw [←size p q u v];exact Dual.exterior _ _ _ _

variable {u v} {x : Row}

theorem opened (e : Ready p q u v x) :
    Dual.Ready p q (cells (selected p q) u) (cells (!selected p q) v) x := by
  unfold Dual.Ready
  rw [size];exact e

variable (a : Fit p s u v)
include a

theorem selectedFit : Single.Fit p s (cells (selected p s.pc) u) := by
  unfold Single.Fit
  dsimp only
  rw [exact_size,if_pos (show selected p s.pc=Twin.axis (p s.pc) from rfl)]
  exact a.1

theorem complement :
    Twin.odd (Twin.size (!selected p s.pc) (cells (!selected p s.pc) v))=
      decide (Twin.value s (!selected p s.pc)=0) := by
  rw [exact_size,if_pos rfl,a.2,Twin.parityPower]

variable (e : Ready p s.pc u v x)
include e

theorem population :
    (tape x (count u v) u.length).count true=2^(Twin.value s (selected p s.pc)-1) := by
  have g := display p s.pc (opened p s.pc e)
  dsimp only at g
  rw [size,length] at g
  have c := selectedFit p s a
  dsimp only [Single.Fit] at c
  rw [g,Dual.size,c,Twin.firstPower];rfl

theorem exists_mark : ∃j,j<u.length ∧ raw x (count u v) j=true :=
  find _ _ _ _ (population p s a e)

variable (l : ¬Two.stopped p s)
include l

omit e in
theorem outcome :
    scan zero (slots p s.pc (cells (selected p s.pc) u) (cells (!selected p s.pc) v))=
      Pair.pairValue p s := by
  rw [slots,join,Single.first p s (selectedFit p s a),tail,scan,keep]
  have adj := Pair.adjust (Pair.down p s.pc) (Pair.same p s.pc)
    (Twin.value s (Twin.axis (p s.pc)))
  dsimp only at adj
  rw [show tested p s=decide (Twin.value s (Twin.axis (p s.pc))=0) from rfl,adj,
    Pair.switched]
  have c := complement p s a
  dsimp only [selected] at c ⊢
  rw [c]
  let b := tested p s
  let d := selected p s.pc
  change Quad.Q.mk b ((Pair.down p s.pc && Pair.same p s.pc b &&
    decide (Twin.value s d-1=0)) ^^ (!Pair.same p s.pc b && decide (Twin.value s (!d)=0)))=_
  have g := Pair.updated p s l
  dsimp only [Pair.pairValue] at g ⊢
  rw [←g]
  dsimp only [b,d,selected]
  cases Pair.same p s.pc (tested p s) <;> simp

theorem result :
    let m := count u v
    Pair.read x m=Pair.pairValue p s ∧
    Pair.after p s.pc (Pair.read x m)=(Two.step p (Two.step p s)).pc ∧
    (∀t,detector.fires (run x t) ↔
      t=date m ∧ Two.stopped p (Two.step p (Two.step p s))) := by
  let w := slots p s.pc (cells (selected p s.pc) u) (cells (!selected p s.pc) v)
  have h : w.length=count u v := (width p s.pc _ _).trans (size p s.pc u v)
  have f := openFires (x:=x) zero w (Pair.stop p s.pc) (by rw [h];exact e)
  have k := openRead (x:=x) zero w [] (Pair.stop p s.pc)
    (by rw [List.append_nil,h];exact e)
  have val : scan zero w=Pair.pairValue p s := outcome p s a l
  rw [List.append_nil,List.length_nil,h,val] at k
  refine ⟨k,?_,?_⟩
  · dsimp only [Pair.read]
    rw [k,Pair.destination]
  intro t
  rw [f,h,val,Pair.halted]

theorem cause (j : Nat) (r : j<u.length) (lit : raw x (count u v) j=true) :
    let m := count u v
    let y := altered x m j
    (∀i,y (tick (2*j)) i≠run x (tick (2*j)) i ↔ i=site m (m-(2*j+1))) ∧
    Pair.read x m=Pair.pairValue p s ∧
    observed y m m 0=Pair.changed (Pair.pairValue p s) ∧
    (∀t,detector.fires (run x t) ↔ t=date m ∧ Two.stopped p (Two.step p (Two.step p s))) ∧
    (∀t,detector.fires (y t) ↔
      t=date m ∧ Pair.stop p s.pc (Pair.changed (Pair.pairValue p s))=true) := by
  obtain ⟨_,_,g,t⟩ := impact p s (opened p s.pc e) j (by rw [length];exact r)
    (by rw [size];exact lit)
  rw [size,outcome p s a l] at g t
  obtain ⟨z,_,k⟩ := result p s a e l
  exact ⟨only _ _ _ _,z,g,k,t⟩

end Rule30.LampStop.Bank.Dual.Axis
