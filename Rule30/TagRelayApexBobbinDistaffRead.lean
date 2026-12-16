import Rule30.TagRelayApexBobbinDistaffCode

/-! The bit at x = 151 is on the received P message. Changing it
leaves the queued B commands intact. Three stationary samples read the
changed residue while those records drain. Five stationary samples
recover the entire residual FIFO once all original highs have gone. -/
namespace Rule30.TagRelay.Apex.Bobbin.Distaff
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin.Fifo (Digit State phase read)
open Sequence (size eval lay)
open Source (date)
set_option Elab.async false
set_option maxHeartbeats 3000000

def editDate (r : Nat) := 52656*r+16852
def exitDate (r : Nat) := 52656*r+17208
def saved (r k : Nat) := 52656*r+51280+52656*k
def path (x : Row) (r : Nat) (e : Bool) (t : Nat) :=
  if e then Selvedge.Flip.trial x (bands r) 6 t else run x t
def stock (r s : Nat) := Selvedge.finish (Selvedge.adjust (plan r s))

theorem whenEq (r : Nat) : Selvedge.Flip.when (bands r) 6=editDate r := by
  rw [Selvedge.Flip.when,cost];rfl

theorem boundary (r : Nat) : Selvedge.Flip.boundary (bands r) 6=exitDate r := by
  rw [Selvedge.Flip.boundary,cost];rfl

theorem before (x : Row) (r : Nat) (e : Bool) {t : Nat} (h : t<editDate r) :
    path x r e t=run x t := by
  cases e
  · rfl
  simp [path,Selvedge.Flip.trial,whenEq,h]

theorem single (x : Row) (r : Nat) (j : Int) :
    path x r true (editDate r) j≠run x (editDate r) j ↔ j=151 := by
  rw [path,if_pos rfl,←whenEq,←show Apex.Flip.site 6=151 by rfl]
  exact Selvedge.Flip.single x (bands r) 6 j

theorem continueFrom (x : Row) (r : Nat) (e : Bool) {t : Nat} (h : editDate r≤t) (k : Nat) :
    path x r e (t+k)=run (path x r e t) k := by
  cases e
  · exact run_add _ _ _
  simp only [path,if_true,Selvedge.Flip.trial,whenEq,
    if_neg (show ¬t+k<editDate r by omega),if_neg (Nat.not_lt.mpr h)]
  rw [←run_add,show t+k-editDate r=t-editDate r+k by omega]

variable {x : Row} {r s : Nat} {b : Bool}

theorem messageBit (g : Prepared x r s) (h : Valid r s b) :
    run x (editDate r) 151=(!b) := by
  have a := Selvedge.Flip.received (pre:=bands r) (k:=6) (post:=post s) g
  rw [enter,h.1,whenEq] at a
  have u := (a 0 (by decide)).symm
  change run x (editDate r) 151=(message (cell none (digit b))).testBit 0 at u
  rw [u]
  cases b <;> decide +kernel

theorem exitReady (g : Prepared x r s) (h : Valid r s b) (e : Bool) :
    Ready (path x r e (exitDate r)) (lay (post s) (stock r s)) (relay b e) := by
  rw [←boundary]
  cases e with
  | false =>
    have a := Selvedge.Flip.original (pre:=bands r) (k:=6) (post:=post s) g
    rw [enter,h.1] at a
    exact a
  | true =>
    have a := Selvedge.Flip.renewed (pre:=bands r) (k:=6) (post:=post s) g
    rw [Selvedge.Flip.changed,enter,h.1] at a
    rw [path,if_pos rfl,←Nat.add_zero (Selvedge.Flip.boundary _ _),Selvedge.Flip.suffix,run]
    exact a

theorem savedReady (g : Prepared x r s) (h : Valid r s b) (e : Bool) :
    Ready (path x r e (saved r 0)) (lay (bands s++flush 5) (stock r s))
      (cell (some (sent b e)) (phase r)) := by
  have a := exitReady g h e
  rw [post,lay,lay] at a
  have z := (command 4).send ((command 4).send a)
  rw [←run_add,←continueFrom x r e (by unfold editDate exitDate;omega),
    show exitDate r+((command 4).cost+(command 4).cost)=saved r 0 by
      change exitDate r+(17036+17036)=_;unfold exitDate saved;omega] at z
  rw [h.1,←(transfer b e).2.2]
  exact z

theorem waiting {k n : Nat} (g : Prepared x r (k+n)) (h : Valid r (k+n) b) (e : Bool) :
    Ready (path x r e (saved r k)) (lay (bands n++flush 5) (stock r (k+n)))
      (cell (some (sent b e)) (phase (r+k))) := by
  have a := savedReady g h e
  rw [join,List.append_assoc,Sequence.lay_append] at a
  have u := Sequence.send (cs:=bands k) a
  rw [cost,←continueFrom _ _ _ (by unfold editDate saved;omega),
    show saved r 0+52656*k=saved r k by unfold saved;omega,transit] at u
  exact u

theorem arrived (g : Prepared x r s) (h : Valid r s b) (e : Bool) :
    Ready (path x r e (saved r s)) (lay (flush 5) (stock r s)) (cell (some (sent b e)) 0) := by
  have a := waiting (k:=s) (n:=0) g h e
  rw [Nat.add_zero,h.2] at a
  exact a

theorem handled (g : Prepared x r s) (h : Valid r s b) (e : Bool) (j : Fin 6) :
    Ready (path x r e (saved r s+17982*j.val)) (lay (flush (5-j.val)) (stock r s))
      (final (sent b e) j.val) := by
  have a := arrived g h e
  have z : flush 5=flush j.val++flush (5-j.val) := by
    unfold flush
    rw [List.replicate_append_replicate,Nat.add_sub_of_le (show j.val≤5 by omega)]
  rw [z,Sequence.lay_append] at a
  have m : size (flush j.val)=17982*j.val := (by decide +kernel :
    ∀k : Fin 6,size (flush k.val)=17982*k.val) j
  have u := Sequence.send (cs:=flush j.val) a
  rw [m,←continueFrom _ _ _ (by unfold editDate saved;omega)] at u
  exact u

theorem closed (g : Prepared x r s) (h : Valid r s b) (e : Bool) :
    Ready (path x r e (finish r s)) (stock r s) (final (sent b e) 5) := by
  have a := handled g h e 5
  rw [show saved r s+17982*(5 : Fin 6).val=finish r s by
    change saved r s+17982*5=_;unfold saved finish;omega] at a
  exact a

def sample (t : Nat → Bool) : Bool := t 0 || (t 11 == t 16)
def observe (x : Row) : Bool := sample (fun j => x j)

theorem measured {y : Row} {q : Digit} (a : Ready x y (cell (some b) q)) :
    observe x=b := by
  have l : 16<span (cell (some b) q) := (by decide +kernel : ∀i : Nibble,16<span i) _
  have u (k : Nat) (h : k≤16) : x k=(code (cell (some b) q)).testBit k := by
    simpa using (a.word k (by omega)).symm
  rw [observe,sample,u 0 (by decide),u 11 (by decide),u 16 (by decide)]
  exact (by decide +kernel : ∀b : Bool,∀q : Digit,sample (code (cell (some b) q)).testBit=b) b q

theorem retained {k n : Nat} (g : Prepared x r (k+n)) (h : Valid r (k+n) b) (e : Bool) :
    observe (path x r e (saved r k))=sent b e := measured (waiting g h e)

theorem physical (g : Prepared x r s) (h : Valid r s b) (e : Bool) (j : Fin 6) :
    residual (Pin.Spool.read (path x r e (saved r s+17982*j.val)))=
      Source.pops (fresh (sent b e)) j.val := by
  rw [Pin.Spool.read_phase (handled g h e j)]
  exact (lastFive _ j).1

theorem genuine (g : Prepared x r s) (h : Valid r s b) (j : Fin 6) :
    residual (Pin.Spool.read (run x (saved r s+17982*j.val)))=
      read (input r s) (date (input r s) (r+1+s+j.val)) := by
  rw [tail h]
  have a := physical g h false j
  rw [path,if_neg (by decide : ¬false=true),sent,if_neg (by decide : ¬false=true)] at a
  exact a

end Rule30.TagRelay.Apex.Bobbin.Distaff
