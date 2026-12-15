import Rule30.DoubleRelayFramePairInput

/-!
Every remaining sequence of X turns accepts both modes. The same
untouched Y strip and ordinary Fold suffix consume whichever mode
actually arrives at the exit.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Wire (At Tape site flow)
open Fixed (Bits)

def route (ps : List Task) (bs : Bits) (b l : Bool) :=
  ps++(.leave::(bank .debit bs 1++[.bias b l]))
def rest (ps : List Task) (bs : Bits) (b l : Bool) :=
  tape (route ps bs b l)++Frame.deck (Frame.suffix bs)
def span (ps : List Task) (bs : Bits) (b l : Bool) :=
  (route ps bs b l).length+(Frame.suffix bs).length
def weight (bs : Bits) (b l : Bool) := value (l::b::bs)
def closing (q : Bool) (n y : Nat) := mix (tm y) (Layout.flip q n)

structure Future (m : Nat) (x : Row) (q : Bool) (n : Nat) (ps : List Task) (bs : Bits)
    (b l : Bool) : Prop where
  live : Live (test q n (weight bs b l)) x
  result : flow (rest ps bs b l) q=closing q n (weight bs b l)
  read : ∃ rs : List Item,
    Observed x (site m (rest ps bs b l).length) (span ps bs b l) rs ∧
    Run (test q n (weight bs b l)) rs (finish (closing q n (weight bs b l)))

variable {ps : List Task} {m n : Nat} {bs : Bits} {x : Row} {b l q : Bool}

theorem sizeRest (ps : List Task) (bs : Bits) (b l : Bool) :
    (rest ps bs b l).length=11*span ps bs b l := by
  rw [rest,List.length_append,(strand _ false).1,Frame.length,span,Nat.mul_add]

theorem routeProgram (h : Many .turn n ps) (q : Bool) (bs : Bits) (b l : Bool) :
    let p := route ps bs b l
    let r := mix b (mix l (Layout.flip q n))
    Run (test q n (weight bs b l)) (messages p q) (lift (Frame.scan (value bs) r)) ∧
    send p q=r := by
  have g := many .debit bs 1
  rw [Nat.mul_one] at g
  obtain ⟨a,c⟩ := transfer h q (value (l::b::bs))
  obtain ⟨e,v⟩ := collect g (Layout.flip q n) 0 (sum b.toNat l)
  rw [Nat.zero_add,show sum b.toNat l+4*value bs=value (l::b::bs) by
    rw [value,value];unfold sum;omega] at e
  have f := ((a.join (leave _ _)).join e).join (bias _ _ b l)
  dsimp only [route]
  rw [(combined _ _ _).1,(combined _ _ _).2,c,send,messages,
    show Task.leave.act (Layout.flip q n)=Layout.flip q n from rfl,
    (combined _ _ _).1,(combined _ _ _).2,v]
  simp only [messages,send,List.append_nil,List.append_assoc] at f ⊢
  exact ⟨f,rfl⟩

theorem closes (q : Bool) (n : Nat) (bs : Bits) (b l : Bool) :
    mix (tm (value bs)) (mix b (mix l (Layout.flip q n)))=closing q n (weight bs b l) := by
  rw [closing,weight,Fixed.addBit l,Fixed.addBit b]
  cases tm (value bs) <;> cases b <;> cases l <;> cases Layout.flip q n <;> rfl

theorem opposite (q : Bool) (n y : Nat) :
    closing (!q) n y=(!closing q n y) := by
  rw [closing,closing,Wire.flipNot,complement]

theorem future (e : bs=[] ∨ Frame.Peak bs) (t : Many .turn n ps)
    (h : At m x (rest ps bs b l) q) : Future m x q n ps bs b l := by
  obtain ⟨p,z⟩ := routeProgram t q bs b l
  have o : flow (rest ps bs b l) q=closing q n (weight bs b l) := by
    rw [rest,joined,(strand _ _).2,z,Frame.result e,closes]
  have d := h
  rw [rest] at d
  have a := walk d
  rw [z] at a
  obtain ⟨r,c,v⟩ := Frame.observeTail e a
  have j := join d (legacy rfl a c)
  have f := p.join (baseRun v)
  rw [closes] at f
  exact ⟨j.live h (sizeRest _ _ _ _) rfl o f,o,_,j,f⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
