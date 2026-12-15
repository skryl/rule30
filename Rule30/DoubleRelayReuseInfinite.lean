import Rule30.DoubleRelayReuseEdit
import Rule30.DoubleRelayGuardInfinite

/-! A repeated two-write register, arbitrary-width bank and packet
receiver. The entire rewritten two-bit value becomes the next eastern
operand. Only values one and two occur in this alternating circuit. -/
namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Routing.Op Ruler

def observe (x : Row) := Guarded.after x 42 68
def circuit (k : Nat) (y : Row) := install true (bank k y)
def advance (k : Nat) (x : Row) := Guarded.after x (239+13*k) (353+22*k)
def Round (k : Nat) (x : Row) :=
  Seen true x ∧ observe x 0=(!x 0) ∧ Paid k (observe x)

variable {x y : Row} {k n i : Nat} {w : Widths}

theorem circuitPins (k : Nat) {m : Nat} (h : Pins x m y) :
    Pins (circuit k x) (353+22*k+m) (circuit k y) := by
  have a := installPins true (tapePins (binary 0 k) (portPins h))
  rw [length,show 68+(22*k+(285+m))=353+22*k+m by omega] at a
  exact a

theorem clock (k : Nat) (x : Row) : advance k x=loop k (observe x) := by
  rw [advance,show 239+13*k=42+(197+13*k) by omega,show 353+22*k=68+(285+22*k) by omega,
    ←Guarded.after_after,alignedLoop]
  rfl

theorem turn (h : LeftEq x (circuit k y)) (g : x 1=true) :
    Round k x ∧ LeftEq (advance k x) y ∧ advance k x 0=(!x 0) ∧ advance k x 1=true := by
  unfold circuit at h
  obtain ⟨u,l,s,t⟩ := send h g
  have e : observe x 0=(!x 0) := s.trans (by cases x 0 <;> rfl)
  obtain ⟨r,p,q,a⟩ := pay (observe x) (k:=k) l t
  rw [clock]
  exact ⟨⟨u,e,r⟩,p,q.trans e,a⟩

def motor (k : Nat) : Guarded.Tile where
  ticks := 239+13*k
  cells := 353+22*k
  pos := by omega
  act c := !c
  make := circuit k
  Observed := Round k
  preserve := circuitPins k
  send := turn

def series (w : Widths) (n : Nat) := motor (w n)
def seed (w : Widths) (c : Bool) := Guarded.seed (series w) c
def pass (w : Widths) (c : Bool) (n : Nat) := Guarded.stage (series w) (seed w c) n
def time (w : Widths) (n : Nat) := Guarded.time (series w) n
def span (w : Widths) (n : Nat) := Guarded.width (series w) n
def site (w : Widths) (n : Nat) : Int := time w n-(span w n:Int)

theorem timeNext (w : Widths) (n : Nat) :
    time w (n+1)=time w n+(239+13*w n) := rfl

theorem spanNext (w : Widths) (n : Nat) :
    span w (n+1)=span w n+(353+22*w n) := rfl

theorem physical (w : Widths) (c : Bool) (n : Nat) (j : Int) :
    pass w c n j=run (seed w c) (time w n) (j+site w n) := by
  rw [pass,Guarded.site]
  unfold time site;rw [Int.add_sub_assoc];rfl

theorem next (w : Widths) (c : Bool) (n : Nat) :
    pass w c (n+1)=advance (w n) (pass w c n) :=
  Guarded.next _ _ _

def Ready (w : Widths) (n : Nat) (x : Row) :=
  LeftEq x (Guarded.tape (series w) n) ∧ x 1=true

theorem Ready.supply (a : Ready w n x) :
    LeftEq x (circuit (w n) (Guarded.tape (series w) (n+1))) :=
  a.1.trans (Guarded.supply _ _)

theorem Ready.next (a : Ready w n x) :
    let y := advance (w n) x
    Round (w n) x ∧ Ready w (n+1) y ∧ y 0=(!x 0) := by
  obtain ⟨r,p,h,g⟩ := turn a.supply a.2
  exact ⟨r,⟨p,g⟩,h⟩

theorem active (w : Widths) (c : Bool) (n : Nat) : Ready w n (pass w c n) :=
  ⟨(Guarded.execute _ _ _).1,(Guarded.execute _ _ _).2.2.1⟩

def incoming (x : Row) := east (frame (view x) 11)
def outgoing (x : Row) := digit (frame (view x) 40)
def total (k : Nat) (x : Row) := closing (observe x) k

theorem Round.values (a : Round k x) :
    incoming x=2-(x 0).toNat ∧ outgoing x=1+(x 0).toNat ∧
    total k x=(if x 0 then 0 else 2^k-1) := by
  have l := a.2.2.2.1
  rw [a.2.1] at l
  refine ⟨a.1.eastWritten,a.1.rewritten.trans ?_,?_⟩
  · cases x 0 <;> rfl
  unfold total
  cases e : x 0 <;> simp [e] at l ⊢ <;> omega

/-- The fresh pair is computed in the orbit, by debit of the next
eastern register. Its two numerical bits equal the prior second result. -/
theorem transfer (a : Ready w n x) :
    let y := advance (w n) x
    incoming x+outgoing x=3 ∧ incoming y=outgoing x ∧
    outgoing y=incoming x ∧ Round (w n) x ∧ Round (w (n+1)) y := by
  obtain ⟨r,t,h⟩ := a.next
  have f := t.next.1
  dsimp only
  rw [r.values.1,r.values.2.1,f.values.1,f.values.2.1,h]
  cases x 0 <;> exact ⟨rfl,rfl,rfl,r,f⟩

theorem sustained (w : Widths) (c : Bool) (n : Nat) :
    let x := pass w c n
    let y := pass w c (n+1)
    incoming x+outgoing x=3 ∧ incoming y=outgoing x ∧
    outgoing y=incoming x ∧ Round (w n) x ∧ Round (w (n+1)) y := by
  dsimp only;rw [next];exact transfer (active _ _ _)

theorem periodic (k : Nat) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(478+26*k) ∧
      ∀ c j, j< -((353+22*k:Nat):Int)-a →
        seed (fun _ => k) c (j-r)=seed (fun _ => k) c j := by
  have e : Guarded.span (motor k)=478+26*k := by
    change max (353+22*k) (2*(239+13*k))=_;omega
  have a := Guarded.bounded (motor k)
  rw [e] at a;exact a

end Rule30.Two.Feedback.Five.OutPort.Reuse
