import Rule30.TrackChimeFrostStripFilter

/-! The first stream selects exactly the positive multiples of the
base period. The second first selects the same dates, then selects
the octal digits of the padded input. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Group := List (Fin 81)
def bits : Group → Nat
  | [] => 0
  | a::z => a.val+bits z

def chunks (n : Nat) : Group :=
  ⟨n%80,by omega⟩::List.replicate (n/80) 80

theorem total (n : Nat) : bits (chunks n)=n := by
  have a (j : Nat) : bits (List.replicate j 80)=80*j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,bits,ih,Nat.mul_succ,Nat.add_comm];rfl
  rw [chunks,bits,a]
  exact Nat.mod_add_div n 80

def batch (d : Fin 4) (z : Group) := z.map (fun a => (d,a))

theorem first (z : Group) {f : Wire} {n q : Nat} (h : Train f n q) :
    ∃g,(batch 0 z).foldl shift (f,f)=(g,g) ∧ Train g n (2^bits z*q) := by
  induction z generalizing f q with
  | nil => exact ⟨f,rfl,by simpa [bits] using h⟩
  | cons a z ih =>
    have a' := h.filter (Nat.two_pow_pos a.val)
    rw [Nat.zero_mul,Nat.add_zero] at a'
    rw [batch,List.map_cons,List.foldl_cons,batchA,bits,Nat.add_comm a.val,Nat.pow_add,Nat.mul_assoc]
    exact ih a'

theorem following {f : Wire} {q : Nat} (h : Train f q q) (r : Nat) (l : 0<r) :
    Train (Divider.choose f r (r-1)) (r*q) (r*q) := by
  have g := h.filter (show r-1<r by omega)
  rw [Nat.add_comm,←Nat.succ_mul,show (r-1).succ=r by omega] at g
  exact g

theorem last (z : Group) {f : Wire} {q : Nat} (h : Train f q q) :
    ∃g,(batch 1 z).foldl shift (f,f)=(g,g) ∧ Train g (2^bits z*q) (2^bits z*q) := by
  induction z generalizing f q with
  | nil => exact ⟨f,rfl,by simpa [bits] using h⟩
  | cons a z ih =>
    rw [batch,List.map_cons,List.foldl_cons,batchB,bits,Nat.add_comm a.val,Nat.pow_add,Nat.mul_assoc]
    exact ih (following h _ (Nat.two_pow_pos a.val))

theorem equal {f g : Wire} {n q : Nat} (a : Train f n q) (b : Train g n q) : f=g :=
  funext fun i => Bool.eq_iff_iff.mpr ((a.2 i).trans (b.2 i).symm)

theorem serial (u v : Word) (f : Wire) :
    Snap.stages (u++v) f=Snap.stages v (Snap.stages u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,Snap.stages,Snap.stages,ih]

theorem zeroAppend (a b : Nat) : Pin.zeros (a+b)=Pin.zeros a++Pin.zeros b := by
  induction a with
  | zero => simp [Pin.zeros]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [Pin.zeros,List.replicate_succ,List.cons_append] at ih ⊢
    rw [ih]

theorem zeros (z : Group) (g : Wire) {f : Wire} {n q : Nat} (h : Train f n q) :
    (batch 2 z).foldl shift (g,f)=(g,Snap.stages (Pin.zeros (bits z)) f) := by
  induction z generalizing f n q with
  | nil => rfl
  | cons a z ih =>
    have u := Snap.pulse (Pin.zeros a.val) h
    have e := equal u (Snap.chain _ h)
    rw [batch,List.map_cons,List.foldl_cons,batchZ]
    change (batch 2 z).foldl shift (g,Snap.mask (Pin.zeros a.val) f)=_
    rw [ih u,e,bits,zeroAppend,serial]

theorem digits (w : Word) (s : Streams) :
    (w.map digit).foldl shift s=(s.1,Snap.stages w s.2) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,List.foldl_cons,one,ih,Snap.stages]

end Rule30.TrackChime.Frost.Strip
