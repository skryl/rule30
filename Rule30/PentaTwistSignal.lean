import Rule30.PentaTwistSlots

/-! The alarm compares unrestricted fields when the independent
controls produce a high. Setting the one generated cell to either
value agrees with the corresponding logical head intervention. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Ivy.Fifo (Word config)
open HiddenTile.Balance (detector launch firstAt)
set_option Elab.async false

def data (u v : Word) := payload (lhs u) (rhs u v)
def threshold (u v : Word) := (rhs u v).length
def top (u v : Word) := launch (threshold u v) (data u v).length
def row (x y : Bool) (u v : Word) := machine x y (lhs u) (rhs u v)

theorem lengths (u v : Word) :
    (lhs u).length=4+12*(2*u.length+1) ∧ (rhs u v).length=12*(u.length+v.length+1) := by
  simp [lhs,rhs,pad,dozen,Lever.triple];omega

theorem comparison (u v : Word) :
    (data u v).count true<threshold u v ↔ u.count true<v.count true := by
  have h := Curtain.counts (rhs u v)
  have p := counts u v
  rw [data,payload,List.count_append,List.count_append,h.2,threshold]
  simp [lead,List.count_replicate];omega

variable (x y : Bool) (u v : Word)

theorem signal :
    detector.eventually (row x y u v) ↔ (x ^^ y)=true ∧ u.count true<v.count true := by
  change detector.eventually (board x y (threshold u v) (data u v)) ↔ _
  rw [board,(sends x y).alarm,comparison]

theorem alarm :
    detector.eventually (row x y u v) ↔ drains (program x y u v) :=
  (signal _ _ _ _).trans (correct _ _ _ _).symm

theorem reading (t : Nat) :
    firstAt (row x y u v) t ↔ drains (program x y u v) ∧ t=Balance.arrival (data u v) := by
  change firstAt (board x y (threshold u v) (data u v)) t ↔ _
  rw [board,(sends x y).reading,comparison,correct]

def setPin (x y : Bool) (u v : Word) (d : Bool) : Row := fun i =>
  if i=top u v+81 then d else run (row x y u v) 1 i

def diagnostic (x y : Bool) (u v : Word) (d : Bool) (t : Nat) :=
  if t=0 then row x y u v else run (setPin x y u v d) (t-1)

theorem pin : run (row x y u v) 1 (top u v+81)=(x ^^ y) :=
  (gate x y (threshold u v) (data u v)).2.2.2

theorem shift (d : Bool) : setPin x y u v d=run (row (d ^^ y) y u v) 1 := by
  have eq : (d ^^ y)=x ∨ (d ^^ y)=(!x) := by cases d <;> cases x <;> cases y <;> decide
  rcases eq with g|g
  · rw [g]
    funext i
    rw [setPin]
    split
    · rename_i h
      rw [h,pin,←g];simp
    rfl
  rw [g]
  change _=run (board (!x) y (threshold u v) (data u v)) 1
  rw [←collapse]
  funext i
  rw [setPin,change]
  change (if i=top u v+81 then d else run (row x y u v) 1 i)=
    (if i=top u v+81 then !(run (row x y u v) 1 i) else run (row x y u v) 1 i)
  split
  · rename_i h
    rw [h,pin]
    cases d <;> cases x <;> cases y <;> first | rfl | contradiction
  rfl

theorem before : ¬detector.fires (row x y u v) := by
  intro g
  have p : firstAt (row x y u v) 0 := ⟨g,fun _ _ => Nat.zero_le _⟩
  have z := ((reading _ _ _ _ _).mp p).2
  unfold Balance.arrival at z;omega

theorem changed (d : Bool) (t : Nat) :
    detector.fires (diagnostic x y u v d t) ↔ detector.fires (run (row (d ^^ y) y u v) t) := by
  by_cases h : t=0
  · subst t
    exact iff_of_false (before x y u v) (before (d ^^ y) y u v)
  rw [diagnostic,if_neg h,shift,←run_add,show 1+(t-1)=t by omega]

theorem edited (d : Bool) :
    (∃t,detector.fires (diagnostic x y u v d t)) ↔
      Halts CTS.next CTS.halted (head d (tail x y u v)) := by
  simp only [changed]
  rw [outputTest]
  change detector.eventually (row (d ^^ y) y u v) ↔ _
  rw [signal];simp

theorem coupled :
    let w := program x y u v
    let z := row x y u v
    let j := top u v
    let f := tail x y u v
    let t := Lever.landing (slots (lhs u) (rhs u v))
    let b := run z 1 (j+81)
    read z j originals=control x y ∧
      tape w 12=input (lhs u) (rhs u v)++output x y ∧
      (output x y)[5]?=some b ∧ b=(x ^^ y) ∧
      read (run z 29) (j+29) updates=packed x y ∧
      dates.map (fun s => run z s (j+98))=packed x y ∧
      run z t (j+↑t+80)=b ∧
      config source w (w.length+5)=head b f ∧
      (detector.eventually z ↔ drains w) ∧
      ∀d,(∃s,detector.fires (diagnostic x y u v d s)) ↔
        Halts CTS.next CTS.halted (head d f) := by
  dsimp only
  rw [pin]
  let k := threshold u v
  let p := data u v
  exact ⟨inputs x y k p,issued x y _ _,(computed x y).2.2,rfl,spatial x y k p,
    stationary x y k p,echo x y k p _ (by unfold Lever.landing;omega),
    actual x y u v,alarm x y u v,edited x y u v⟩

end Rule30.Penta.Slant.Twist
