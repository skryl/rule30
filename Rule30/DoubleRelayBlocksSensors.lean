import Rule30.DoubleRelayBlocksWidth

/-!
Each block uses just the first high cell of its header, read at the
header's opening tick. The record for the remainder has a two-digit
header as well, so the b input is available before the first Y test.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (Tape At site)
open Fixed (Bits)

abbrev Sensors := Nat → Bool
def skip (f : Sensors) (j : Nat) : Sensors := fun i => f (j+i)
def signal (ds : Tape) : Sensors := fun i => (ds[i]?.map classOf).getD false

def gather : Nat → Nat → Sensors → Bits
  | 0,_,_ => []
  | w+1,j,f => f 0::gather w (2*j) (skip f (2+5*j))

def observed : Nat → Sensors → List Readout
  | 0,_ => []
  | w+1,f =>
    let g := skip f (span w 1)
    let h := skip g 7
    ⟨gather w 1 f,g 0,gather w 1 h⟩::observed w (skip h (span w 1+5))

def high (x : Row) (s : Int) (n : Nat) : Sensors :=
  fun j => (Fold.high x s n j).getD false

def read (x : Row) (s : Int) (w : Nat) :=
  route (observed w (high x s (width w))) true

theorem later (ds es : Tape) : skip (signal (ds++es)) ds.length=signal es := by
  funext i
  rw [skip,signal,signal,List.getElem?_append_right (by omega),
    show ds.length+i-ds.length=i by omega]

theorem seen (b : Bool) (ds : Tape) : signal (header b++ds) 0=b := by
  cases b <;> rfl

theorem fields (op : Tape) (e : op.length=5) (bs : Bits) (j : Nat) (ds : Tape) :
    gather bs.length j (signal (stripe op bs j++ds))=bs := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    let u := header b++copies op j []
    have p : stripe op (b::bs) j++ds=u++(stripe op bs (2*j)++ds) := by
      unfold u
      rw [stripe,List.append_assoc,List.append_assoc,
        ←Fixed.copyJoin,←Fixed.copyJoin]
      rfl
    have l : u.length=2+5*j := by
      unfold u;rw [List.length_append,Fixed.copyLength _ _ e];rfl
    have v := later u (stripe op bs (2*j)++ds)
    rw [l] at v
    rw [List.length_cons,gather,p,v,ih]
    unfold u;rw [List.append_assoc,seen]

theorem readings (bs : Bits) : observed bs.length (signal (deck bs))=records bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    let u := header b++tail b
    let v := stripe back bs 1
    let r := v++back++deck bs
    have p : deck (b::bs)=stripe unit bs 1++(u++r) := by
      unfold u r v;rw [deck];simp [List.append_assoc]
    have a := later (stripe unit bs 1) (u++r)
    rw [stripeLength _ (by rfl)] at a
    have l : skip (signal (u++r)) 7=signal r := later _ _
    have t : signal (u++r) 0=b := by unfold u;rw [List.append_assoc,seen]
    have g : gather bs.length 1 (signal r)=bs := by unfold r v;rw [List.append_assoc,fields _ (by rfl)]
    have s : skip (signal r) (span bs.length 1+5)=signal (deck bs) := by
      have z := later (v++back) (deck bs)
      rw [List.length_append,show v.length=span bs.length 1 from stripeLength back rfl _ _] at z
      exact z
    rw [p,List.length_cons,observed,records]
    simp only [fields unit (by rfl),a,t,l,g,s,ih]

theorem physicalHigh {m : Nat} {x : Row} {ds : Tape} {q : Bool} (h : At m x ds q) :
    high x (site m ds.length) ds.length=signal ds := by
  funext j;rw [high,Fold.raw h,signal]

theorem controller {m : Nat} {x : Row} {bs : Bits} {q : Bool} (h : At m x (deck bs) q) :
    read x (site m (width bs.length)) bs.length=plan bs true := by
  have e := physicalHigh h
  rw [length] at e
  rw [read,e,readings];rfl

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
