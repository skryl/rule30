import Rule30.ForwardLoomBraidPeriod

/-! Each operation reads the protected register and the latest pin, then
writes any chosen Boolean function into the same register of a new packet.
The next pin remains free. All four eastern continuations are checked. -/
namespace Rule30.ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq preserve readied act)

abbrev Key := Fin 16
def evaluate (f : Key) (a b : Bool) := f.val.testBit (2*a.toNat+b.toNat)
def gate (f : Key) (v : Bool) : Op :=
  let q : Nat := [689318,68517,108695,1683676,377807,662017,124859,331029,
                  329967,96481,291844,50241,66821,301971,1188094,691422][f.val]!
  ⟨12,22,q ^^^ v.toNat,11⟩

set_option maxHeartbeats 10000000

theorem certified : ∀f : Key,∀v : Bool,(gate f v).Safe := by
  have h : ∀f : Key,∀v : Bool,∀a : Fin 1,∀b : Fin 4,
      (gate f v).guard a.val b.val=true := by decide +kernel
  exact fun f v => ⟨by change 11≤12;decide,by change 22≤2*11;decide,h f v⟩

theorem table : ∀f : Key,∀v a o b : Bool,∀e : Fin 4,
    (gate f v).gate 9 (State.word ⟨a,o,false,b⟩)
      (State.word ⟨evaluate f a b,true,false,v⟩) e.val=true := by decide +kernel

def operate (x : Row) := view (run x 12) (-10)

theorem compute {x y : Row} {a o b : Bool} {f : Key} {v : Bool}
    (l : LeftEq x ((gate f v).load y)) (g : Block x ⟨a,o,false,b⟩) :
    LeftEq (operate x) y ∧ Block (operate x) ⟨evaluate f a b,true,false,v⟩ := by
  obtain ⟨h,j⟩ := readied (certified f v) l
  have e : (gate f v).turn x=operate x := by
    funext i
    change run x 12 (i+12-22)=run x 12 (-10+i)
    congr 1;omega
  have w := act (certified f v) h g (table f v a o b)
  rw [e] at w j
  exact ⟨j,w⟩

def install (p : Program) (y : Row) (n : Nat) : Nat → Row
  | 0 => y
  | t+1 => (cmd (p n)).load (install p y (n+1) t)

def launch (s : Program) (a : Bool) (k : Nat) (y : Row) : Row := fun j =>
  if j<0 then install (differences (channel s)) y 0 (4*k+1) j else seed s a j

theorem close (p : Program) (y : Row) (n t : Nat) :
    Routing.Op.Pins (install p y n t) (14*t) (deck p n) := by
  induction t generalizing n with
  | zero => intro i u l;omega
  | succ t ih =>
    intro i u l
    rw [install,installed p n i l]
    exact preserve (safe (p n)) (ih _) i (by change -↑(14+14*t:Nat)≤i;omega) l

theorem completion (p : Program) (y : Row) (n t : Nat) (x : Row)
    (l : LeftEq x (install p y n t)) : LeftEq (frame x t) y := by
  induction t generalizing n x with
  | zero => rw [first];exact l
  | succ t ih =>
    obtain ⟨_,z⟩ := readied (safe (p n)) l
    rw [Nat.add_comm,add]
    apply ih (n+1)
    intro j h
    change run x 8 (-6+j)=_
    have q := z j h
    change run x 8 (j+8-14)=_ at q
    rwa [show -6+j=j+8-14 by omega]

theorem intact (s : Program) (a : Bool) (k : Nat) (y : Row)
    {t : Nat} (ht : t≤4*k+1) {i : Int} (hi : 0≤i) :
    frame (launch s a k y) t i=frame (seed s a) t i := by
  apply light_cone
  intro j l _
  unfold origin at l
  rw [launch]
  split
  · rename_i z
    rw [seed,board,if_pos z]
    exact close _ _ _ _ j (by omega) z
  rfl

theorem ready (s : Program) (a : Bool) (k : Nat) (y : Row) :
    LeftEq (frame (launch s a k y) (4*k+1)) y ∧
    ∃o : Bool, Block (frame (launch s a k y) (4*k+1)) ⟨a,o,false,s k⟩ := by
  refine ⟨completion (differences (channel s)) y 0 _ _ (fun _ l => if_pos l),?_⟩
  have g : Station (seed s a) (differences (channel s)) 0 := start _ _
  obtain ⟨q,h⟩ := (g.after (4*k+1)).block
  have d := (congrArg State.latch h.bits).symm.trans (protectedBit s a k)
  have b := (congrArg State.pin h.bits).symm.trans ((arrival s a (4*k+1)).trans (bits s k).1)
  have m : q.mid=false := by
    rw [←h.bits,g.transition]
    change pin (seed s a) (4*k)=false
    rw [arrival]
    cases k with
    | zero => rfl
    | succ k => rw [show 4*(k+1)=4*k+4 by omega];exact (bits s k).2.2.2
  refine ⟨q.old,?_⟩
  rw [show State.mk a q.old false (s k)=q by rw [←d,←b,←m]]
  intro i l
  rw [intact _ _ _ _ (by omega) (by omega)]
  exact h i l

theorem fire (s : Program) (a : Bool) (k : Nat) (f : Key) (v : Bool) (y : Row) :
    let x := launch s a k ((gate f v).load y)
    let z := operate (frame x (4*k+1))
    LeftEq z y ∧ Block z ⟨evaluate f a (s k),true,false,v⟩ := by
  obtain ⟨l,o,g⟩ := ready s a k ((gate f v).load y)
  exact compute l g

end Rule30.ForwardLoom.Braid
