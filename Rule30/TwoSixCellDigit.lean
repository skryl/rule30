import Rule30.TwoSixCell

/-!
Wiring with separated single-digit projections. The three output
cones for a digit use the same flag. An X test uses the raw low bit.
A Y test uses two trit bits, whose NOR is computed at tick one.
-/
namespace Rule30.Two.Six.Cell

def sense (m : Mode) (d : Nat) : Bool × Bool := match m with
  | .half => (d.testBit 0,false)
  | .third => ((d%3).testBit 0,(d%3).testBit 1)
  | .stay => (true,false)
  | _ => (false,false)

def pass (m : Mode) (d : Nat) := !((sense m d).1 || (sense m d).2)

def copy (m : Mode) (d : Nat) (u v : Bool) : Part :=
  ⟨3,(sense m d).1,(sense m d).2,u,v⟩

def two (m : Mode) (d a b f : Nat) (i : Fin 3) :=
  copy m d (if i.val=0 then (a/3).testBit 0 else (b%3).testBit (i.val-1))
    (f.testBit i.val)

def three (x : Bool) (a b : Nat) (i : Fin 3) : Part :=
  ⟨⟨i.val,by omega⟩,x,b.testBit 0,a.testBit 1,a.testBit (if i.val=0 then 0 else 2)⟩

def part (m : Mode) (d a b c : Nat) (i : Fin 3) : Part := match m with
  | .twice => two m d a b b i
  | .third => two m d b c b i
  | .triple => three false a b i
  | .half => three (d.testBit 0) b c i
  | .stay => copy m d (b.testBit i.val) (b.testBit i.val)

theorem copy_flag (m : Mode) (d : Nat) (u v : Bool) : (copy m d u v).flag=pass m d := rfl

theorem copy_output (m : Mode) (d : Nat) (u v f : Bool) :
    (copy m d u v).output f=if f then u else v := rfl

theorem part_flag (m : Mode) (d a b c : Nat) (i : Fin 3) :
    (part m d a b c i).flag=pass m d := by
  cases m <;> first | rfl | simp [part,three,Part.flag,pass,sense,show i.val≠3 by omega]

theorem two_output (m : Mode) (d a b f : Nat) (i : Fin 3) (y : Bool)
    (u : a<6) (v : b<6) :
    (two m d a b f i).output y=(if y then 2*(b%3)+a/3 else f).testBit i.val := by
  rw [two,copy_output]
  cases y with
  | false => rfl
  | true =>
    have e : ∀ a b : Fin 6, ∀ i : Fin 3,
        (if i.val=0 then (a.val/3).testBit 0 else (b.val%3).testBit (i.val-1))=
          (2*(b.val%3)+a.val/3).testBit i.val := by decide +kernel
    exact e ⟨a,u⟩ ⟨b,v⟩ i

theorem three_output (x : Bool) (a b : Nat) (i : Fin 3) (y : Bool)
    (u : a<6) (v : b<6) :
    (three x a b i).output y=(if y then 3*(b%2)+a/2 else a).testBit i.val := by
  have e : ∀ a b : Fin 6, ∀ i : Fin 3, ∀ x y : Bool,
      (three x a.val b.val i).output y=
        (if y then 3*(b.val%2)+a.val/2 else a.val).testBit i.val := by decide +kernel
  exact e ⟨a,u⟩ ⟨b,v⟩ i x y

def allowed (m : Mode) (y : Bool) := m=.triple → y=true

def active (m : Mode) (y : Bool) : Mode := if y then m else .stay

theorem part_output (m : Mode) (d a b c : Nat) (i : Fin 3) (y : Bool) (k : allowed m y)
    (u : a<6) (v : b<6) (w : c<6) :
    (part m d a b c i).output y=(gate (active m y) a b c).testBit i.val := by
  cases m with
  | twice => rw [part,two_output _ _ _ _ _ _ _ u v];cases y <;> rfl
  | third =>
    rw [part,two_output _ _ _ _ _ _ _ v w,Nat.add_comm (2*(c%3))]
    cases y <;> rfl
  | triple => rw [part,three_output _ _ _ _ _ u v,k rfl];rfl
  | half =>
    rw [part,three_output _ _ _ _ _ v w,Nat.add_comm (3*(c%2))]
    cases y <;> rfl
  | stay => rw [part,copy_output];cases y <;> rfl

end Rule30.Two.Six.Cell
