import Rule30.PentaTollEastStrikeGridFifoCadenceReceipts

/-! A fully finite test on a recording, without an external register,
queue word or clock. Missing samples are provisionally low. A report
is allowed only when all requested indices belong to the recording. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open Overlay (parse)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1200

def clip (f : Bits) (n : Nat) := List.ofFn fun i : Fin n => f i.val
def play (w : Word) (i : Nat) := w[i]?.getD false
def digits (f : Bits) (n : Nat) := List.ofFn fun i : Fin n => f (3*i.val)
def load (w : Word) := parse 0 (digits (play w) (w.length/3))
def check (c : Settings) (w : Word) (i : Nat) :=
  ((c.receipts (play w) (i+1)).all fun t => decide (t<w.length)) && c.accepts (play w) i

def report (w : Word) : Bool :=
  match load w with
  | none => false
  | some z => (List.range w.length).any (check (fromNumber z) w)

theorem clipLength (f : Bits) (n : Nat) : (clip f n).length=n := List.length_ofFn

theorem played (f : Bits) (n k : Nat) (l : k<n) : play (clip f n) k=f k := by
  rw [play,clip,List.getElem?_ofFn,dif_pos l];rfl

theorem init (f : Bits) (n : Nat) : load (clip f n)=parse 0 (digits f (n/3)) := by
  rw [load,clipLength]
  apply congrArg (parse 0)
  unfold digits
  congr 1
  funext i
  exact played _ _ _ (by omega)

theorem longer (f : Bits) {m n : Nat} (h : m≤n) : digits f m <+: digits f n := by
  unfold digits
  apply List.isPrefix_iff_getElem.mpr
  refine ⟨by rw [List.length_ofFn,List.length_ofFn];exact h,?_⟩
  intro i a
  rw [List.getElem_ofFn,List.getElem_ofFn]

theorem retain (m z : Nat) (w r : Word) (e : parse m w=some z) :
    parse m (w++r)=some z := by
  match w with
  | [] => contradiction
  | false::_ => exact e
  | [true] => contradiction
  | true::b::v => exact retain (2*m+b.toNat) z v r e
termination_by w.length

theorem extend {m z : Nat} {w v : Word} (e : parse m w=some z) (u : w <+: v) :
    parse m v=some z := by
  obtain ⟨r,rfl⟩ := u
  exact retain _ _ _ _ e

theorem valid (c : Settings) (f : Bits) (n i : Nat) (e : check c (clip f n) i=true) :
    c.accepts f i=true := by
  rw [check,Bool.and_eq_true,List.all_eq_true,clipLength] at e
  have h := c.consistent (play (clip f n)) f i
    (fun j l => played _ _ j (of_decide_eq_true (e.1 j l)))
  exact h.2.symm.trans e.2

theorem boundedList (w : List Nat) : ∃n,∀t∈w,t<n := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons b w ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+b+1,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨by omega,fun t l => by have := h t l;omega⟩

theorem complete (c : Settings) (f : Bits) (i : Nat) (e : c.accepts f i=true) :
    ∃k,∀n,k≤n → i<n ∧ check c (clip f n) i=true := by
  obtain ⟨m,y⟩ := boundedList (c.receipts f (i+1))
  refine ⟨m+i+1,?_⟩
  intro n l
  have h := c.consistent f (play (clip f n)) i
    (fun j r => (played _ _ j (by have := y j r;omega)).symm)
  rw [check,Bool.and_eq_true,List.all_eq_true,clipLength,←h.1,←h.2]
  exact ⟨by omega,fun t r => decide_eq_true (by have := y t r;omega),e⟩

theorem observed (f : Bits) (n : Nat) (h : report (clip f n)=true) :
    ∃z,load (clip f n)=some z ∧ ∃i,(fromNumber z).accepts f i=true := by
  rw [report] at h
  split at h
  · contradiction
  rename_i z e
  obtain ⟨i,_,g⟩ := List.any_eq_true.mp h
  exact ⟨z,e,i,valid _ _ _ _ g⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
