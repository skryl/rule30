import Rule30.TrackSpoolQuotientDelayPaceChargeTrace
import Rule30.TrackSpoolQuotientDelayPaceDense

/-!
A charged queue step. A dense cyclic tag pair sweep presents an
arbitrary head and tail. The new 68-tick delay holds a separate
optional singleton appendant, while all tail slots keep their order.
The occupancy flag is at the low end of the number, but its logical
position is after the tail. The next head comes from the tail.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Queue
open Order (Word binary bits)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Idle Pair)
open HiddenTile.Relay (put)
open Ruler (frame)

def data (b : Bool) (w : Word) : Code := (1,!b)::Dense.load 32 w
def load (x : Row) (j : Int) (b : Bool) (w : Word) := board x j (data b w)
def baseTime (n : Nat) := age (data false (List.replicate n false))
def headTime (w : Word) := atTime (baseTime w.length) (binary w)
def outTime (b : Bool) (w : Word) := date (baseTime w.length) (binary w) b
def clock (n r : Nat) := (r-549)/68-baseTime n
def suffix (n r : Nat) := bits n (clock n r/16)
def append (n r : Nat) := if parity (clock n r) then [true] else []
def result (n r : Nat) : CTS.Config Dense.program := ⟨Dense.second,suffix n r++append n r⟩

def First (x : Row) (j : Int) (n r : Nat) :=
  Idle (drive (baseTime n)) x (port j) r ∧
    ¬Pair (drive (baseTime n)) (frame x r) (port j) r

theorem code (b : Bool) (w : Word) :
    (data b w).map Prod.fst=1::Dense.weights 32 w.length ∧
    (data b w).map Prod.snd=(b::w).map Bool.not ∧
    bound (data b w)+32=1+32*2^w.length ∧
    Halve.value (data b w)=b.toNat+32*binary w := by
  obtain ⟨a,d,e,f⟩ := Dense.size 32 w
  have l := fit (Dense.load 32 w)
  unfold Halve.value at f ⊢
  simp only [data,List.map_cons,a,d,bound,sum]
  cases b <;> simp <;> omega

theorem stable (b : Bool) (w : Word) :
    age (data b w)=baseTime w.length ∧
    width (pack (data b w))=width (pack (data false (List.replicate w.length false))) := by
  let v := List.replicate w.length false
  have r (d : Bool) (z : Word) : (data d z).length=z.length+1 := by
    simpa using congrArg List.length (code d z).2.1
  have c : v.length=w.length := List.length_replicate
  have y : bound (data b w)=bound (data false v) := by
    have f := (code b w).2.2.1
    have g := (code false v).2.2.1
    rw [c] at g
    omega
  have e : Pace.base (data b w)=Pace.base (data false v) := by rw [Pace.base,Pace.base,r,r,c,y]
  have d : padding (data b w)=padding (data false v) := by rw [padding,padding,e]
  have f := dimensions (data b w)
  have g := dimensions (data false v)
  change age (data b w)=age (data false v) ∧
    width (pack (data b w))=width (pack (data false v))
  rw [age,age,Pace.base,Pace.base,(size _).1,(size _).2.2,(size _).1,(size _).2.2,
    f.2.2.1,g.2.2.1,r,r,c,y,d]
  exact ⟨rfl,rfl⟩

theorem contact (x : Row) (j : Int) (b : Bool) (w : Word) :
    let y := load x j b w
    let r := outTime b w
    frame y (headTime w) (pin j)=b ∧ First y j w.length r ∧
    Trace y (port j) r b (parity (binary w)) := by
  have a := (code b w).2.2.2
  obtain ⟨g,e,h,_⟩ := charge x j a
  have t := trace x j a
  rw [(stable b w).1] at g e h t
  exact ⟨g,⟨e.1,h⟩,t⟩

theorem First.unique {x : Row} {j : Int} {n r s : Nat}
    (a : First x j n r) (b : First x j n s) : r=s := by
  have l : ¬r<s := fun g => a.2 (b.1 r g)
  have u : ¬s<r := fun g => b.2 (a.1 s g)
  omega

theorem timing (b : Bool) (w : Word) :
    clock w.length (outTime b w)=written (binary w) b := by
  unfold clock outTime date
  omega

theorem kept (b : Bool) (w : Word) :
    suffix w.length (outTime b w)=w ∧
    append w.length (outTime b w)=(if b then [true] else []) := by
  rw [suffix,append,timing,written,parity,
    show (16*binary w+b.toNat)/16=binary w by cases b <;> simp <;> omega,
    show (16*binary w+b.toNat)%2=b.toNat by cases b <;> simp <;> omega,
    show decide (b.toNat=1)=b by cases b <;> decide]
  exact ⟨by simpa using Order.low w [],rfl⟩

theorem source {x : Row} {j : Int} {b : Bool} {w : Word} {r : Nat}
    (h : First (load x j b w) j w.length r) :
    result w.length r=CTS.next (Tag.state Dense.program Dense.start (Dense.pairs (b::w))) ∧
    frame (load x j b w) (r-1) (port j)=parity (clock w.length r) := by
  obtain ⟨_,f,t⟩ := contact x j b w
  rw [h.unique f,result,(kept b w).1,(kept b w).2,Dense.sweep,t.1,timing,written,parity,
    show (16*binary w+b.toNat)%2=b.toNat by cases b <;> simp <;> omega]
  cases b <;> simp [CTS.initial,CTS.next,Dense.program,Dense.second]

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Queue
