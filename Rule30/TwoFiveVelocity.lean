import Rule30.TwoFiveVelocityBand

/-!
One input bit selects a quantity of zero versus m at every positive
Compass observation m. A fixed left tape supplies all observations.
Both branches start on the same background and differ at one site.
-/
namespace Rule30.Two.Feedback.Five.Velocity
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Routing.Op (LeftEq)
open Ruler (frame)

def prototype : Row := fun i => if i=1 then true else word.testBit (i+156).toNat

def load (y : Row) := FromRay.install prototype (-156) 78 y

def arm := load (fun j => stock 0 (j-13))

def wire (p : Row) (q : Bool) : Row := fun i =>
  if i<0 then p i else if i=0 then q else decide (i=1)

def input (q : Bool) := wire arm q
def magnitude (q : Bool) (m : Nat) := if q then m else 0

variable {x y : Row} {q : Bool} {m : Nat}

theorem wire.ready (p : Row) (q : Bool) :
    LeftEq (wire p q) p ∧ wire p q 0=q ∧ wire p q 1=true :=
  ⟨fun _ hi => if_pos hi,by simp [wire],by simp [wire]⟩

theorem prepare (l : LeftEq x (load y)) (g : x 1=true) :
    Armed x ∧ ∀ i< -13, head x i=y (i+13) := by
  refine ⟨⟨?_,g⟩,?_⟩
  · intro i hi
    rw [l _ (by omega),load,FromRay.high _ _ _ _ _ (by omega),prototype,if_neg (by omega),
      show ((-156:Int)+↑i+156).toNat=i by omega]
  intro i hi
  have eq : frame x 78 (i+ -143)=frame (load y) 78 (i+ -143) :=
    light_cone (fun j _ top => l _ (by omega))
  rw [head,shift,eq,load,FromRay.low _ _ _ _ _ (by omega),
    show i+ -143- -156=i+13 by omega]

theorem lanes (l : LeftEq x arm) (g : x 1=true) :
    Lane (mode (x 0)) (head x) 0 (loc (x 0)) := by
  obtain ⟨a,b⟩ := prepare l g
  exact a.lane rfl (fun i hi => by rw [b i hi,Int.add_sub_cancel])

theorem move (h : Lane (mode q) y 0 (loc q)) (pos : 0<m) :
    Lane (form (magnitude q m)) (frame y (820*m)) (820*m) (gap (magnitude q m)-940*m) ∧
    Clean y 0 (820*m) (-940*m) := by
  cases q with
  | false =>
    have a := Lane.left (x:=y) (a:=0) (t:=0) h (20*m)
    rw [show 41*(20*m)=820*m by omega,Nat.zero_add,
      show (0:Int)-47*↑(20*m:Nat)= -940*m by omega] at a
    simpa [magnitude,form,gap] using a
  | true =>
    have a := Lane.right (x:=y) (a:=-5) (t:=0) h (82*m)
    rw [show 10*(82*m)=820*m by omega,Nat.zero_add,
      show (-5:Int)-9*↑(82*m:Nat)=202*m-5-940*m by omega] at a
    rw [magnitude,if_pos rfl,form,gap,if_neg (by omega),if_neg (by omega)]
    exact ⟨a.1,fun t ht i hi => a.2 t ht i (by omega)⟩

theorem read (h : Lane (mode q) y 0 (loc q)) (pos : 0<m) :
    Record (magnitude q m) (checkpoint y m) := by
  have a := (move h pos).1
  refine ⟨?_,?_,?_⟩
  · intro i lo hi
    rw [checkpoint,shift,a.early _ (by omega),stock,stock]
    exact bit.same (by omega)
  · intro i hi
    rw [checkpoint,shift,show gap (magnitude q m)+i+ -940*m=
      gap (magnitude q m)-940*m+i by omega]
    exact a.2.1.1 _ hi
  obtain ⟨u,lt,v⟩ := a.2.1.2
  refine ⟨u,lt,?_⟩
  intro i hi
  rw [checkpoint,shift,show gap (magnitude q m)+↑(form (magnitude q m)).span+i+ -940*m=
    gap (magnitude q m)-940*m+↑(form (magnitude q m)).span+i by omega]
  exact v _ hi

theorem physical (x : Row) (m : Nat) (j : Int) :
    checkpoint (head x) m j=run x (78+820*m) (j-65-120*m) := by
  rw [checkpoint,head,Rotor.Front.move,←Ruler.add,shift,shift,frame]
  congr 1
  omega

theorem meter (l : LeftEq x arm) (g : x 1=true) (pos : 0<m) :
    Record (magnitude (x 0) m) (checkpoint (head x) m) ∧
    run x (78+820*m) (-62-120*m)=(!x 0) := by
  have r := read (lanes l g) pos
  refine ⟨r,?_⟩
  have z := r.zero
  rw [physical,show (3:Int)-65= -62 by decide] at z
  rw [z]
  cases x 0 <;> simp [magnitude,show m≠0 by omega]

theorem grow (q : Bool) (pos : 0<m) :
    Record (magnitude q m) (checkpoint (head (input q)) m) ∧
    run (input q) (78+820*m) (-62-120*m)=(!q) := by
  obtain ⟨a,b,c⟩ := wire.ready arm q
  have r := meter a c pos
  rwa [b] at r

theorem single (j : Int) : input false j≠input true j ↔ j=0 := by
  by_cases e : j=0 <;> simp [input,wire,e]

theorem upper (q : Bool) (j : Int) (hi : 1<j) : input q j=false := by
  rw [input,wire,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem lower (l : LeftEq x arm) (g : x 1=true) (j : Int) (lo : j< -2028) :
    x j=stock 0 (j-715) := by
  have a := (prepare l g).2
  have e (i : Int) (hi : i< -871) : frame (shift x 715) 78 i=stock 78 i := by
    have u := a (i+858) (by omega)
    rw [head,shift,show i+858+ -143=i+715 by omega] at u
    rw [Rotor.Front.move,shift,u,stock,stock]
    exact bit.same (by omega)
  have b := recover_left _ _ _ e (j-715) (by omega)
  rwa [shift,Int.sub_add_cancel] at b

theorem exterior (q : Bool) (j : Int) (lo : j< -2028) :
    input q j=stock 0 (j-715) :=
  lower (wire.ready arm q).1 (wire.ready arm q).2.2 _ lo

end Rule30.Two.Feedback.Five.Velocity
