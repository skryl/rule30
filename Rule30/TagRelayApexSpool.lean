import Rule30.TagRelayApexSpoolCode

/-! The same four commands perform every cyclic-tag step on an admitted
word. At every visit five raw sites recover the current variable-length
queue. A separate raw bit in the live crossing controls the append. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed code span)
open HiddenTile.Ivy.Fifo (Word line)
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

def state (i : Nibble) (e : Edits) : Nat → Nibble
  | 0 => i
  | n+1 =>
    let j := state i e n
    advance (cursor n) j ((e n).getD (sense j))

def word (i : Nibble) (e : Edits) (n : Nat) := tape (cursor n) (state i e n)
def input (i : Nibble) := Stream.input program i
def Prepared (x : Row) (i : Nibble) := Ready x (Stream.tape program 0) i ∧ used 0 i=true

def identify (f : Nat → Bool) : Nibble :=
  let k := (f 0).toNat+2*(f 1).toNat+4*(f 5).toNat+8*(f 16).toNat+16*(f 20).toNat
  [1,5,2,3,5,5,15,5,6,5,5,11,13,5,10,5,14,5,5,8,12,5,7,5,9,5,5,5,4,5,5,0][k]!

def read (x : Row) := identify (fun j => x j)
def inspect (x : Row) (e : Edits) (n : Nat) := tape (cursor n) (read (Serial.frame x e n))

variable {x y : Row} {i : Nibble} {e : Edits}

theorem identify_code (i : Nibble) : identify (code i).testBit=i := by decide +revert +kernel

theorem read_phase (h : Ready x y i) : read x=i := by
  have m : 20<span i := (by decide +kernel : ∀a : Nibble,20<span a) i
  have a (j : Nat) (l : j≤20) : x j=(code i).testBit j := by
    simpa using (h.word j (by omega)).symm
  rw [read,identify,a 0 (by decide),a 1 (by decide),a 5 (by decide),a 16 (by decide),
    a 20 (by decide)]
  exact identify_code _

theorem prepared (h : used 0 i=true) : Prepared (input i) i := ⟨placed _ _,h⟩

theorem resume (g : Prepared x i) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n) (Stream.tape program n) (state i e n) := by
  induction n with
  | zero => exact g.1
  | succ n ih =>
    have a : Ready (Serial.frame x e n)
        (drive (table (cursor n)) (Stream.tape program (n+1))) (state i e n) :=
      ⟨ih.base.trans (Stream.installed program n),ih.word⟩
    have u : Serial.read (Serial.frame x e n)=sense (state i e n) := Pin.generated a
    rw [Serial.frame,Serial.applyAt,u]
    have q := Pin.selected a ((e n).getD (sense (state i e n)))
    rw [selected] at q
    exact q

theorem powered (g : Prepared x i) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n)
      (drive (table (cursor n)) (Stream.tape program (n+1))) (state i e n) :=
  let h := resume g e n
  ⟨h.base.trans (Stream.installed program n),h.word⟩

theorem valid (a : used 0 i=true) (l : Legal e) (n : Nat) :
    used (cursor n) (state i e n)=true := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [next_cursor]
    exact (checked _ _ _ ih (l n)).1

theorem inspect_eq (g : Prepared x i) (e : Edits) (n : Nat) :
    inspect x e n=word i e n := by
  rw [inspect,read_phase (resume g e n)]
  rfl

theorem physical (g : Prepared x i) (l : Legal e) (n : Nat) :
    sent x e n=front (word i e n) :=
  (Pin.generated (powered g e n)).trans (sense_word _ _ (valid g.2 l n)).1

theorem selected_value (x : Row) (e : Edits) (n : Nat) :
    delivered x e n=(e n).getD (sent x e n) := by
  rw [delivered,Serial.applyAt,write,replace,if_pos rfl]
  rfl

theorem decision (g : Prepared x i) (l : Legal e) (n : Nat) :
    word i e (n+1)=pop (cursor n) (delivered x e n) (word i e n) := by
  have h : sent x e n=sense (state i e n) :=
    (physical g l n).trans (sense_word _ _ (valid g.2 l n)).1.symm
  rw [selected_value,h,word,next_cursor]
  exact (checked _ _ _ (valid g.2 l n) (l n)).2

theorem raw_decision (g : Prepared x i) (l : Legal e) (n : Nat) :
    inspect x e (n+1)=pop (cursor n) (delivered x e n) (inspect x e n) := by
  rw [inspect_eq g,inspect_eq g,decision g l]

theorem untouched (g : Prepared x i) (n : Nat) :
    word i Serial.quiet n=line source (tape 0 i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decision g quiet,selected_value,physical g quiet]
    change pop _ (front _) _=_
    rw [issued,ih]
    exact (HiddenTile.Ivy.Fifo.tick _ _ _).symm

theorem observe (g : Prepared x i) (n : Nat) :
    tape (cursor n) (read (run x (541959*n)))=line source (tape 0 i) n := by
  rw [←untouched g,←inspect_eq g,inspect,Serial.raw]

theorem sample (g : Prepared x i) (n : Nat) :
    run x (541959*n+440031) 42512=front (line source (tape 0 i) n) := by
  rw [←untouched g,←physical g quiet,Retry.raw]
  rfl

end Rule30.TagRelay.Apex.Pin.Spool
