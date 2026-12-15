import Rule30.TwoFiveDevice
import Rule30.Ruler

/-!
A two-tick packet output. States 2 and 0 begin with the same two
bits, and still have the same two leading rays after one tick.
These two common pairs shield every earlier ray. At the second
tick, ray zero carries the selected bit and ray one is a true guard.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Routing Routing.Op Packet Recurrent

def encode (q : Bool) : State := if q then 0 else 2

def back (bits : Nat) : Op := ⟨1,2,bits,1⟩
def rewind (bits : Nat) (y : Row) : Row := fun i => (back bits).load y (i-2)
def shield (target : Row) := rewind 2 (rewind 1 target)

theorem secure (bits : Nat) : (back bits).Safe := by
  refine ⟨by change 1≤1;decide,by change 2≤2*1;decide,?_⟩
  intro i j
  simp [Op.guard,Op.reach,back,agree,Plan.Packed.ones]

theorem rewound {x y : Row} {bits : Nat} (l : LeftEq x (rewind bits y)) (a : Has x 0 2 bits) :
    LeftEq (Ruler.frame x 1) y := by
  let z : Row := fun i => x (i+2)
  have h : LeftEq z ((back bits).load y) := by
    intro i hi
    by_cases f : i+2<0
    · unfold z;rw [l _ f,rewind,Int.add_sub_cancel]
    have e := (ready (secure bits) y).1
    have g := (a (i+2).toNat (by omega)).symm.trans (e _ (by change (i+2).toNat<2;omega))
    rw [show (0:Int)+↑(i+2).toNat=i+2 by omega,
      show -(↑(back bits).width:Int)+↑(i+2).toNat=i by change -(↑(2:Nat):Int)+_=i;omega] at g
    exact g
  intro i hi
  have u := (readied (secure bits) h).2 i hi
  change run (fun j => x (j+2)) 1 (i+1-2)=_ at u
  rw [show (fun j : Int => x (j+2))=(fun j => x (j-(-2))) by funext j;congr,translate,show i+1-2-(-2)=i+1 by omega] at u
  exact u

private theorem head {x y : Row} {q : Bool} (v : Held x y (encode q)) :
    Has x 0 2 2 ∧ Has (Ruler.frame x 1) 0 2 1 ∧
    Ruler.frame x 2 0=q ∧ Ruler.frame x 2 1=true := by
  have a := v.data
  have b := a.after (m:=2) 1 (by decide)
  have c := a.after (m:=2) 2 (by decide)
  refine ⟨a.replace (by decide) (by cases q <;> decide),?_,?_,?_⟩
  · have f := b.replace (m:=2) (b:=1) (by decide) (by cases q <;> decide)
    intro i hi
    rw [f _ hi,Ruler.frame,show (0:Int)+↑(1:Nat)+↑i=0+↑i+↑(1:Nat) by omega]
  · exact (c 0 (by decide)).symm.trans (by cases q <;> decide)
  exact (c 1 (by decide)).symm.trans (by cases q <;> decide)

theorem send {x target : Row} {q : Bool} (v : Held x (shield target) (encode q)) :
    LeftEq (Ruler.frame x 2) target ∧ Ruler.frame x 2 0=q ∧ Ruler.frame x 2 1=true := by
  obtain ⟨a,b,c⟩ := head v
  refine ⟨?_,c⟩
  rw [show 2=1+1 from rfl,Ruler.add]
  exact rewound (rewound v.base a) b

def drive (f : State → Bool) := Device.map (fun s => encode (f s))

theorem transmit {x target : Row} {s : State} {f : State → Bool}
    (v : (drive f).Live x (shield target) s) :
    let z := Ruler.frame (frame x 10) 2
    LeftEq z target ∧ z 0=f s ∧ z 1=true := by
  have h := (drive f).run v
  change Held (frame x (drive f).cost) (shield target) ((drive f).action s) at h
  rw [drive,Device.cost_map,Device.apply_map] at h
  exact send h

end Rule30.Two.Feedback.Five.OutPort
