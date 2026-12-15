import Rule30.DoubleRelayGuard

/-!
A signed two-bit operand. The incoming guarded bit at 0 decrements
the actual bits at rays -18 and -13. Two more ticks route the
written high bit alone into a fresh guarded command. Arbitrary
material to the east of the guard is allowed.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Routing Routing.Op Packet Plan.Packed Recurrent

abbrev Digit := Fin 4

def word (a : Digit) := 1941737+16*(a.val/2)+512*(a.val%2)
def cmd (a : Digit) : Op := ⟨11,22,word a,11⟩
def load (a : Digit) (y : Row) := (cmd a).load (shield y)
def opened (x : Row) := 2*(x (-18)).toNat+(x (-13)).toNat
def close (x : Row) : Row := fun i => run x 11 (i-11)
def digit (v : Row) := 2*(v 4).toNat+(v 9).toNat
def minus (a : Digit) (q : Bool) := (a.val+if q then 3 else 0)%4
def sign (a : Digit) (q : Bool) := decide (2≤minus a q)

theorem safe (a : Digit) : (cmd a).Safe := by
  refine ⟨by change 11≤11;decide,by change 22≤2*11;decide,?_⟩
  intro i j
  simp [Op.guard,Op.reach,cmd,agree,ones]

private theorem packIn (a : Digit) :
    2*((word a).testBit 4).toNat+((word a).testBit 9).toNat=a.val := by
  decide +revert +kernel

def upper (q : Bool) (v : Fin 256) := join 1 2 (q.toNat+2) v.val

set_option maxHeartbeats 5000000 in
private theorem packOut (a : Digit) (q : Bool) (v : Fin 256) :
    let y := evolve (join 1 22 (word a) (upper q v)) 11
    agree 4 y 6=true ∧ y.testBit 4=sign a q ∧
    2*(y.testBit 4).toNat+(y.testBit 9).toNat=minus a q := by
  decide +revert +kernel

structure Written (v y : Row) (q : Bool) : Prop where
  base : LeftEq v (shield y)
  guard : Has v 0 4 6
  high : v 4=q

theorem write {x y : Row} {a : Digit} (h : LeftEq x (load a y)) (g : x 1=true) :
    opened x=a.val ∧ digit (close x)=minus a (x 0) ∧
      Written (close x) y (sign a (x 0)) := by
  obtain ⟨p,u⟩ := readied (safe a) h
  have e : Has x (-22) 22 (word a) := p
  have b : Has x 0 2 ((x 0).toNat+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simp only [Int.natCast_zero,Int.add_zero];cases x 0 <;> rfl
    rw [show (0:Int)+↑(1:Nat)=1 by decide,g];cases x 0 <;> rfl
  let v : Fin 256 := ⟨pack (fun i => x (2+i)) 8,pack_lt _ _⟩
  have f : Has x 2 8 v.val := by intro i hi;simp [v,pack_bit,hi]
  have t := e.append (b.append f)
  have r := t.after (m:=10) 11 (by decide)
  have z : Has (close x) 0 10 (evolve (join 1 22 (word a) (upper (x 0) v)) 11) := by
    intro i hi
    rw [upper,r i hi,close]
    congr 1;omega
  obtain ⟨k,l,m⟩ := packOut a (x 0) v
  refine ⟨?_,?_,?_,z.replace (by decide) k,?_⟩
  · exact (show 2*(x (-22+↑(4:Nat))).toNat+(x (-22+↑(9:Nat))).toNat=a.val by
      rw [←e 4 (by decide),←e 9 (by decide),packIn])
  · rw [z 4 (by decide),z 9 (by decide)] at m;exact m
  · intro i hi
    have o := u i hi
    change run x 11 (i+11-22)=_ at o
    rw [show i+11-22=i-11 by omega] at o;exact o
  rw [z 4 (by decide)] at l;exact l

theorem Written.flip {v y : Row} {q : Bool} (h : Written v y q) :
    Written (toggle v 4) y (!q) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi;rw [toggle,if_neg (by omega),h.base _ hi]
  · intro i hi;rw [toggle,if_neg (by omega),h.guard _ hi]
  rw [toggle,if_pos rfl,h.high]

theorem Written.send {v y : Row} {q : Bool} (h : Written v y q) :
    LeftEq (Ruler.frame v 2) y ∧ Ruler.frame v 2 0=q ∧ Ruler.frame v 2 1=true := by
  have a : Has v 0 2 2 := h.guard.replace (by decide) (by decide)
  have b : Has (Ruler.frame v 1) 0 2 1 := by
    have e := (h.guard.after (m:=2) 1 (by decide)).replace
      (m:=2) (b:=1) (by decide) (by decide)
    intro i hi
    rw [e i hi,Ruler.frame,show (0:Int)+↑(1:Nat)+↑i=0+↑i+↑(1:Nat) by omega]
  refine ⟨?_,?_⟩
  · rw [show 2=1+1 from rfl,Ruler.add]
    exact rewound (rewound h.base a) b
  have b0 : v 0=false := (h.guard 0 (by decide)).symm
  have b1 : v 1=true := (h.guard 1 (by decide)).symm
  have b2 : v 2=true := (h.guard 2 (by decide)).symm
  have b3 : v 3=false := (h.guard 3 (by decide)).symm
  change localRule (localRule (v 0) (v 1) (v 2)) (localRule (v 1) (v 2) (v 3))
      (localRule (v 2) (v 3) (v 4))=q ∧
    localRule (localRule (v 1) (v 2) (v 3)) (localRule (v 2) (v 3) (v 4))
      (localRule (v 3) (v 4) (v 5))=true
  rw [b0,b1,b2,b3,h.high];cases q <;> cases v 5 <;> decide

def step (x : Row) : Row := fun i => run x 13 (i-9)

theorem shift (x : Row) : step x=Ruler.frame (close x) 2 := by
  funext i
  unfold step close Ruler.frame
  rw [translate,← run_add,show i+↑(2:Nat)-11=i-9 by omega]

theorem sendDigit {x y : Row} {a : Digit} (h : LeftEq x (load a y)) (g : x 1=true) :
    LeftEq (step x) y ∧ step x 0=sign a (x 0) ∧ step x 1=true := by
  rw [shift];exact (write h g).2.2.send

end Rule30.Two.Feedback.Five.OutPort
