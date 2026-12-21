import Rule30.GridRevisitMajoritySignedZeroDigits

/-!
The first emitted bit is an input to each later arithmetic slot.
Two slots enact a controlled NOT on a third register cell. This
file is a certificate on actual traces, independent of placement.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Ripple (history)
open Twin.Stage
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def raw (a v : Bool) : Nat := (if a then 2 else 1)+(if v then 0 else 8)
def input (a v : Bool) : Nat := a.toNat + 2*(!a).toNat + 4*a.toNat + 8*v.toNat
def state (a b h d : Bool) : Nat := (a ^^ b).toNat + 4*(!h).toNat + 8*(!d).toNat

def start (b : Bool) := digits (if b then "212002" else "202002")
def advance (b : Bool) := start b ++ digits "022102"
def pre (a h d : Bool) : Nat := (if a then 2 else 1)+4*(!h).toNat+8*(!d).toNat

variable {x : Tape} {n i j : Nat} {a b h d v : Bool}

private theorem deliver4 {y : Tape} {w z : Nat} {t : Trace}
    (g : Window x n 4 w.testBit) (e : drop y n=fillTrace t (drop x n))
    (q : Repeat.manyBits t w%16=z) :
    Window y n 4 z.testBit := by
  intro j l
  change drop y n j=_
  rw [e,fillLocalMany (x:=drop x n) (y:=w.testBit) g _ _ l,Repeat.many_ok,←q,
    show (16:Nat)=2^4 from rfl,Nat.testBit_mod_two_pow]
  simp [l]

theorem initial (g : Window x n 4 (raw a v).testBit)
    (e : Future x n (digits "20021220")) : Window (steps x 8) n 4 (input a v).testBit := by
  apply deliver4 g (t:=digits "02212002")
  · rw [Repeat.before,show trace (steps x 8) n 8=digits "02212002" from e]
  cases a <;> cases v <;> decide +kernel

theorem turn (g : Window x n 4 (state a true h d).testBit)
    (e : Future x n (advance b).reverse) :
    Window (steps x 12) n 4 (state a b (!h) (d ^^ (a && h))).testBit := by
  apply deliver4 g (t:=advance b)
  · rw [Future,List.length_reverse,List.reverse_reverse,show (advance b).length=12 by
      cases b <;> rfl] at e
    rw [Repeat.before,e]
  cases a <;> cases b <;> cases h <;> cases d <;> decide +kernel


theorem inCycle (g : Window x n 4 (pre a h d).testBit) (e : Distance x n 1) :
    Window (steps x 12) n 4 (pre a (!h) (d ^^ (a && h))).testBit := by
  apply deliver4 g (t:=history)
  · rw [Repeat.before,show trace (steps x 12) n 12=history from e]
  cases a <;> cases h <;> cases d <;> decide +kernel

theorem go (g : Window x n 4 (pre a false d).testBit) (e : Future x n (start b).reverse) :
    Window (steps x 6) n 4 (state a b false d).testBit := by
  apply deliver4 g (t:=start b)
  · rw [Future,List.length_reverse,List.reverse_reverse,show (start b).length=6 by
      cases b <;> rfl] at e
    rw [Repeat.before,e]
  cases a <;> cases b <;> cases d <;> decide +kernel

theorem tick (j : Nat) : digit (j+1)=(!digit j) ∧
    digit ((j+1)/2)=(digit (j/2) ^^ digit j) := by
  unfold digit
  by_cases h : j%2=1 <;> by_cases k : j/2%2=1 <;> simp [h,k] <;> omega

theorem cycles (g : Window x n 4 (raw a v).testBit) (e : Distance x n i) :
    Window (steps x (12*i)) n 4 (pre a (!digit i) (v ^^ (a && digit ((i+1)/2)))).testBit := by
  induction i with
  | zero => cases a <;> cases v <;> exact g
  | succ i ih =>
    obtain ⟨q,r⟩ := e.split
    have z := inCycle (ih q) r
    rw [Nat.mul_succ,steps_add,(tick i).1,(tick (i+1)).2,(tick i).1]
    have b : ∀a d e f : Bool,(d ^^ (a && (e ^^ f)))=(d ^^ (a && e) ^^ (a && f)) := by decide
    rw [b]
    exact z

theorem load (g : Window x n 4 (raw a v).testBit) {m : Nat} (e : Distance x n (3+14*m)) :
    Window (steps x (12*(3+14*m))) n 4 (pre a false (v ^^ (a && digit m))).testBit := by
  have z := cycles g e
  rw [show digit (3+14*m)=true by simp [digit];omega,
    show digit ((3+14*m+1)/2)=digit m by simp [digit];omega] at z
  exact z

theorem early (e : Distance x n (1+i)) : Future x n (digits "20021220") := by
  have a : Future x n ((digits "02212002").reverse ++ digits "1220") := e.split.1
  exact (Live.split a).1

theorem face (e : Running x n i b) : Future x n (start (active i b 0)).reverse := by
  have b' : ∃v,Future x n ((start (active i b 0)).reverse ++ v) := by
    cases i with
    | zero =>
      cases b with
      | false => exact ⟨digits "01222",e.mark.future⟩
      | true => exact ⟨digits "200020",e.mark.future⟩
    | succ i =>
      rw [Nat.add_comm] at e
      rw [active,decide_eq_true (show 0<i+1 by omega),Bool.true_or]
      exact ⟨digits "201220",e.pulses.split.1⟩
  obtain ⟨v,q⟩ := b'
  rw [Future,List.length_reverse,List.reverse_reverse]
  exact (Live.split q).1

theorem more (e : Running x n (1+i) b) :
    Future (steps x 6) n (advance (active i b 0)).reverse := by
  have first : Future x n ((start true).reverse ++ (digits "022102").reverse) := e.pulses.split.1
  have h := (Live.split first).2
  rw [advance,List.reverse_append]
  apply Future.join h
  rw [List.length_reverse,←steps_add]
  exact face e.delay


def data (a d : Bool) (j : Nat) := d ^^ (a && digit (j/2))

theorem arrive (g : Window x n 4 (pre a false d).testBit)
    (e : Running x n i b) (l : j≤i) : Window (steps x (12*j+6)) n 4
    (state a (active i b j) (digit j) (data a d j)).testBit := by
  induction j with
  | zero =>
    have z := go g (face e)
    simpa only [data,show digit (0/2)=false from rfl,Bool.and_false,Bool.xor_false] using z
  | succ j ih =>
    have z := ih (by omega)
    rw [active,decide_eq_true (show j<i by omega),Bool.true_or] at z
    rw [show i=j+(1+(i-(j+1))) by omega] at e
    have q := more (e.delay (i:=j) (j:=1+(i-(j+1))))
    rw [←steps_add,active,show decide (0<i-(j+1))=decide (j+1<i) by simp;omega] at q
    have a := turn z q
    rw [←steps_add,show 12*j+6+12=12*(j+1)+6 by omega] at a
    have b : ∀a d e f : Bool,(d ^^ (a && (e ^^ f)))=(d ^^ (a && e) ^^ (a && f)) := by decide
    rw [data,(tick j).2,(tick j).1,b]
    exact a

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
