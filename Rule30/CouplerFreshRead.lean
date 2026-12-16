import Rule30.CouplerFreshPool

/-! A reader and its comparison branch still work if every bit farther
west than their last causal cone is changed. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

variable {α β γ δ : Bool} {o l : Nat}

structure Data where
  top : Bool
  middle : Bool
  bottom : Bool

def Is (x : Row) (r : Data) := Has x (Triple.record r.top r.middle r.bottom)

def Active (x : Row) (r : Data) := Belt x r.top r.middle r.bottom

structure Op where
  width : Nat
  minimum : Nat
  mode : Bool
  pin : Bool
  add : Bool
  value : Bool

def Op.out (q : Op) (b : Bool) : Data :=
  ⟨q.add,!(second q.mode q.pin),!(first q.mode q.pin b)⟩

def Op.pair (q : Op) (b : Bool) := live (first q.mode q.pin b) (second q.mode q.pin)
def Op.loader (q : Op) (z : Row) (t : Nat) := installX q.mode q.pin q.add z t

def Near (x y : Row) (o : Nat) := ∀i : Int,-(o:Int)≤i → x i=y i

def Read (x : Row) (q : Op) (t : Nat) (b : Bool) :=
  Has (view (run x t) (-21)) (token q.mode q.pin b) ∧
  Has (view (run x (t+78)) (-60)) (q.pair b) ∧ Is (mark x t) (q.out b)

variable {op : Op} {D : Data}

theorem Read.pins (r : Read x op t b) :
    run x t (-1)=b ∧ run x t (-21+pin op.mode)=op.pin := by
  have e := high r.1
  rw [view,show (-21:Int)+20= -1 by decide] at e
  exact ⟨e,low r.1⟩

theorem Read.copy (r : Read x op t b) (l : Near x y (t+403)) :
    Read y op t b := by
  unfold Read Is mark Has at *
  refine ⟨?_,?_,?_⟩
  · rw [←r.1]
    apply Center.words_equal
    intro j _
    rw [view,view]
    exact light_cone (fun _ m _=> (l _ (by omega)).symm)
  · rw [←r.2.1]
    apply Center.words_equal
    intro j _
    rw [view,view]
    exact light_cone (fun _ m _=> (l _ (by omega)).symm)
  rw [←r.2.2]
  apply Center.words_equal
  intro j _
  rw [view,view]
  exact light_cone (fun _ m _=> (l _ (by omega)).symm)

theorem fire (op : Op) (h : Shared z y t) :
    Read (mount (op.loader z t) y) op t (run y t (-1)) ∧
    Active (mark (mount (op.loader z t) y) t) (op.out (run y t (-1))) := by
  have s := store (c:=op.mode) (d:=op.pin) (e:=op.add) h
  have a := reached (c:=op.mode) (d:=op.pin) (p:=Pack.write op.add (Drive.field Triple.loop)) h
  have f := rewrite (c:=op.mode) (d:=op.pin) (p:=Pack.write op.add (Drive.field Triple.loop)) h
  exact ⟨⟨a.2,f.2,s.2⟩,s⟩

def Test (x : Row) (op : Op) (t : Nat) (y : Row) :=
  (∀j<↑op.width,x j=y j) ∧
  (∀u<t,run x u (-1)=run y u (-1)) ∧ Read x op t op.value ∧ Read y op t (!op.value)

theorem Test.copy (h : Test x op t y) (l : Near x z (t+403)) :
    Test z op t (mount z y) := by
  have e : Near y (mount z y) (t+403) := by
    intro j f
    rw [mount]
    split
    · exact (h.1 j (by omega)).symm.trans (l j f)
    rfl
  refine ⟨?_,?_,h.2.2.1.copy l,h.2.2.2.copy e⟩
  · intro j g
    rw [mount]
    split
    · rfl
    exact (l _ (by omega)).symm.trans (h.1 _ g)
  intro u g
  rw [←light_cone (x:=x) (y:=z) (t:=u) (i:=-1) (fun _ f _=>l _ (by omega)),
    ←light_cone (x:=y) (y:=mount z y) (t:=u) (i:=-1) (fun _ f _=>e _ (by omega)),h.2.1 u g]

def Against (x : Row) (op : Op) (D : Data) (n t : Nat) :=
  ∃z m, Active z D ∧ n≠m ∧ op.minimum≤m ∧ m≤op.minimum+2^op.width ∧
    (∀j : Int,0≤j → x j=atAge z n j) ∧ Test x op t (mount x (atAge z m))

theorem Against.copy (h : Against x op D n t) (l : Near x y (t+403)) :
    Against y op D n t := by
  obtain ⟨z,m,g,e,f,a,r,b⟩ := h
  refine ⟨z,m,g,e,f,a,fun j d=>(l _ (by omega)).symm.trans (r _ d),?_⟩
  have w : mount y (mount x (atAge z m))=mount y (atAge z m) := by
    funext j
    unfold mount
    split <;> rfl
  rw [←w]
  exact b.copy l

end Rule30.Coupler.Fresh
