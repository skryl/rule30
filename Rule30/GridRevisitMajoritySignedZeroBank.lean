import Rule30.GridRevisitMajoritySignedZeroLoad

/-!
Any finite memory prefix can be installed independently of all
signed operands. All of it undergoes a different clock when the
first generated comparison is complemented.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Field.Crystal
open Layout (slots)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def low (m : Nat) (a : Bool) (x : Tape) := (!x 0) ^^ (a && digit m)
def high (m : Nat) (a : Bool) (x : Tape) (r : Nat) :=
  Rec.concat (preload m a (low m a x) (drop x 1)) r Script.blank
def boardAt (p : List Op) (u : Input) (a : Bool) (x : Tape) (r : Nat) :=
  board p u a (low p.length a x) (high p.length a x r)
def firstAt (p : List Op) (u : Input) (a : Bool) (x : Tape) (r : Nat) :=
  Rule30.run (boardAt p u a x r) (turnTime p 0)

variable {p : List Op} {u : Input} {a v b d : Bool} {s x : Tape} {n m i j k r : Nat}

theorem outside (p : List Op) (u : Input) (a : Bool) (x : Tape) (r : Nat) (i : Int)
    (l : i< -↑(Script.date p.length)-3-↑r ∨ ↑(Script.center p.length)<i) :
    boardAt p u a x r i=false := by
  have g := Script.size p.length
  rw [boardAt,board,HiddenTile.Fir.view,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    high,Rec.concat,if_neg (by omega)]
  rfl

theorem pin (p : List Op) (u : Input) (a : Bool) (x : Tape) (r : Nat) (j : Fin p.length) :
    boardAt p u a x r (Script.pin p j)=u j := literal _ _ _ _ _ _

theorem common (p : List Op) (u v : Input) (a : Bool) (x : Tape) (r : Nat) (i : Int)
    (e : ∀j,i≠Script.pin p j) : boardAt p u a x r i=boardAt p v a x r i := by
  by_cases g : -↑(Script.date p.length)<i
  · rw [boardAt,boardAt,front _ _ _ _ _ _ g,front _ _ _ _ _ _ g,Script.common _ _ _ _ e]
  rw [show i= -↑(Script.date p.length)-↑(-↑(Script.date p.length)-i).toNat by omega,
    boardAt,boardAt,rear,rear]

theorem install (h : Safe p u 0) (a : Bool) (x : Tape) (r : Nat) :
    ∀i<r+1,memory (firstAt p u a x r) 0 i=x i := by
  intro i l
  have z := first h a (low p.length a x) (high p.length a x r)
  cases i with
  | zero =>
    have f := z.operand
    rw [modified,low] at f
    exact f.trans ((by decide : ∀a b : Bool,(!((!a) ^^ b ^^ b))=a) _ _)
  | succ j =>
    have g := rawMemory h a (low p.length a x) (high p.length a x r)
    have q : ∀i<r,high p.length a x r i=preload p.length a (low p.length a x) (drop x 1) i :=
      fun _ e=>if_pos e
    rw [Nat.add_comm]
    exact (congrFun g j).trans ((fillLocalMany q _ _ (by omega)).trans
      (congrFun (Repeat.packed _ _) j))

theorem apply (h : Safe p u 0) (a : Bool) (x : Tape) (r : Nat) (l : 2*j≤slots p u)
    (e : k≤r) :
    let y := firstAt p u a x r
    memory y j k=Dial.applyAt (source a) j x k ∧
    memory (invert y) j k=Dial.applyAt (source (!a)) j x k := by
  obtain ⟨c,d⟩ := selected h a (low p.length a x) (high p.length a x r) l
  have q (b : Bool) := fillLocalMany (install h a x r) (Dial.route (source b) j) k (by omega)
  exact ⟨(congrFun c k).trans (q a),(congrFun d k).trans (q (!a))⟩

theorem compare (h : Safe p u 0) (a : Bool) (r : Nat) (l : 2*j≤slots p u)
    (e : 48*2^k≤r+1) :
    let y := firstAt p u a empty r
    (∀i≤k,memory y j (Dial.pin (source a) i)=Dial.cell (source a) j (Dial.pin (source a) i)) ∧
    (∀i≤k,memory (invert y) j (Dial.pin (source (!a)) i)=
        Dial.cell (source (!a)) j (Dial.pin (source (!a)) i)) := by
  have g (b : Bool) (i : Nat) (d : i≤k) : Dial.pin (source b) i≤r := by
    have z := Dial.bound (source b) i
    rw [Dial.edge,size] at z
    have q : 2^i≤2^k := Nat.pow_le_pow_right (by decide) d
    omega
  exact ⟨fun i d=>(apply h a empty r l (g a i d)).1,
    fun i d=>(apply h a empty r l (g (!a) i d)).2⟩

theorem residue (h : Safe p u 0) (a : Bool) (r : Nat) (l : 2*j≤slots p u)
    (e : 48*2^k≤r+1) (t : Nat) :
    let y := firstAt p u a empty r
    ((∀i≤k,memory y j (Dial.pin (source a) i)=Dial.cell (source a) t (Dial.pin (source a) i)) ↔
      j%2^(k+1)=t%2^(k+1)) ∧
    ((∀i≤k,memory (invert y) j (Dial.pin (source (!a)) i)=
        Dial.cell (source (!a)) t (Dial.pin (source (!a)) i)) ↔ j%2^(k+1)=t%2^(k+1)) := by
  obtain ⟨c,d⟩ := compare h a r l e
  constructor
  · rw [←Dial.decode (p:=source a)]
    simp only [Dial.Code,Nat.lt_succ_iff]
    exact ⟨fun z i g=>(c i g).symm.trans (z i g),fun z i g=>(c i g).trans (z i g)⟩
  rw [←Dial.decode (p:=source (!a))]
  simp only [Dial.Code,Nat.lt_succ_iff]
  exact ⟨fun z i g=>(d i g).symm.trans (z i g),fun z i g=>(d i g).trans (z i g)⟩

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
