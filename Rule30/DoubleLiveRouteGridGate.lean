import Rule30.DoubleLiveRouteGridBits

/-!
The two tests are ordinary cells of the same row. A forward AND
at site one computes every gated bit. The decoder reads only this
fixed-length block of outputs. No observer counter or control
register is passed between consecutive queries.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)
open Double.Live

variable {m d i : Nat} {q : Label m} {op : Instr (Label m)} {x y : Bool} {z : Row}

def program (q : Label m) (op : Instr (Label m)) (i : Nat) :=
  if i<2 then true
  else if i=2 then Ray.done op
  else if i=3 then false
  else if i<4+bits m then bit q.val (i-4)
  else
    let j := i-(4+bits m)
    bit (target op (j/bits m)) (j%bits m)

def operands (m : Nat) (x y : Bool) (i : Nat) :=
  if i=0 then x
  else if i=1 then y
  else if i=3 then false
  else if i<4+bits m then true
  else rail x y ((i-(4+bits m))/bits m)

def lane (m d i : Nat) := 4+bits m+(bits m*d+i)
def signal (z : Row) (i : Nat) := run z (64*i+61) 1
def pc (m : Nat) (z : Row) := number (fun i => signal z (4+i)) (bits m)
def result (m : Nat) (z : Row) (d : Nat) :=
  number (fun i => signal z (lane m d i)) (bits m)
def choice (m : Nat) (z : Row) := select (result m z)

def Packet (q : Label m) (op : Instr (Label m)) (x y : Bool) (z : Row) :=
  ∃ b c, Fits z b c ∧ ∀ i<span m, b i=program q op i ∧ c i=operands m x y i

theorem bit_pos (m : Nat) : 0<bits m := Nat.succ_pos _

theorem lane_small (h : d<6) (l : i<bits m) : lane m d i<span m := by
  have e := Nat.mul_le_mul_left (bits m) (show d+1≤6 from h)
  rw [Nat.mul_succ] at e
  unfold lane span;omega

theorem Packet.signal (g : Packet q op x y z) (l : i<span m) :
    Grid.signal z i=(program q op i && operands m x y i) := by
  obtain ⟨b,c,h,f⟩ := g
  rw [Grid.signal,(h.compare i).1,(f i l).1,(f i l).2]

theorem Packet.tests (g : Packet q op x y z) : z (-59)=x ∧ z (-123)=(!y) := by
  obtain ⟨b,c,h,f⟩ := g
  have a := f 0 (by unfold span;omega)
  have e := f 1 (by unfold span;omega)
  have r := Route.raw h
  rw [r.2.1,r.2.2.2.1,a.1,a.2,e.1,e.2]
  cases y <;> exact ⟨rfl,rfl⟩

theorem Packet.pc (g : Packet q op x y z) : Grid.pc m z=q.val := by
  apply number_eq (fits (by omega))
  intro i h
  rw [g.signal (by unfold span;omega)]
  simp [program,operands,show ¬4+i<2 by omega,show 4+i≠2 by omega,
    show 4+i≠3 by omega,show 4+i≠1 by omega,show 4+i-4=i by omega,
    show 4+i<4+bits m by omega]

theorem Packet.wire (g : Packet q op x y z) (h : d<6) (l : i<bits m) :
    Grid.signal z (lane m d i)=bit (vote op x y d) i := by
  have b : 4+bits m≤lane m d i := by unfold lane;omega
  have y' := bit_pos m
  have e : lane m d i-(4+bits m)=bits m*d+i := by unfold lane;omega
  rw [g.signal (lane_small h l)]
  simp only [program,operands,if_neg (show ¬lane m d i<2 by omega),
    if_neg (show lane m d i≠0 by omega),if_neg (show lane m d i≠1 by omega),
    if_neg (show lane m d i≠2 by omega),if_neg (show lane m d i≠3 by omega),
    if_neg (Nat.not_lt.mpr b),e,Nat.mul_add_div y',Nat.div_eq_of_lt l,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt l,vote]
  cases rail x y d <;> simp [bit_zero]

theorem Packet.result (g : Packet q op x y z) (h : d<6) :
    Grid.result m z d=vote op x y d :=
  number_eq (vote_fit _ _ _ _) (fun _ l => g.wire h l)

theorem Packet.choice (g : Packet q op x y z) :
    Grid.choice m z=edge op x y :=
  select_eq _ _ _ (fun _ l => g.result l)

theorem Packet.halt (g : Packet q op x y z) :
    Halve.alarm.fires (run z 187) ↔ op=.halt := by
  obtain ⟨b,c,h,f⟩ := g
  have a := f 2 (by unfold span;omega)
  have e := f 3 (by unfold span;omega)
  rw [Halve.alarm,h.event]
  constructor
  · rintro ⟨i,t,r,_⟩
    rw [show i=2 by omega,a.1] at r
    cases op <;> first | rfl | contradiction
  rintro rfl
  exact ⟨2,rfl,a.1,by rw [a.2];simp [operands,show 2<4+bits m by omega],e.1,e.2⟩

end Rule30.Two.Grid
