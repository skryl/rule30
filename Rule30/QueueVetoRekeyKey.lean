import Rule30.PentaVeilRetained

/-! Preserve a chosen finite prefix of physical mask rays and allow
arbitrary changes elsewhere. Each later mask is read from the
new orbit itself when the corresponding word is appended. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def Agrees (q : Panel) (m s K : Nat) (M : Key) := ∀j≤K, M j=mask q m s j

def patch (M : Key) (q : Panel) (y : Row) (m e L : Nat) : Key :=
  fun j => if e≤j ∧ j<e+L then keyAt q y m e L (j-e) else M j

variable {q : Panel} {m s K k e L : Nat} {M : Key} {y : Row}

theorem extend (h : Past.Retains q (q.stream s) y K) (g : Agrees q m s K M)
    (l : m≤e) : Agrees q m s K (patch M q y m e L) := by
  intro j z
  rw [patch]
  split
  next a =>
    have v := h.key m e L (j-e) (by omega)
    rw [v,measured q m s e L (j-e) l (by omega),Nat.add_sub_of_le a.1]
  exact g j z

theorem append (M : Key) (q : Panel) (y : Row) (m e : Nat) (v : Word) :
    paint 0 (keyAt q y m e v.length) v=paint 0 (drop (patch M q y m e v.length) e) v := by
  apply agrees
  intro j l
  rw [drop,patch,if_pos (by omega),Nat.add_sub_cancel_left]

theorem paintEq (w : Word) {M N : Key} (h : ∀i<w.length,M i=N i) (m : Nat) :
    paint m M w=paint m N w := by
  induction w generalizing M N m with
  | nil => rfl
  | cons d v ih =>
    rw [List.length_cons] at h
    rw [paint,paint,digit,digit,h 0 (by omega),
      ih (M:=tail M) (N:=tail N) (fun i z => h (i+1) (by omega))]

theorem faceEq (k : Nat) (w : Word) {M N : Key} (h : ∀i<k+w.length,M i=N i) (m : Nat) :
    face m k M w=face m k N w := by
  induction k generalizing M N m with
  | zero =>
    rw [face,face,paintEq w (N:=N) (fun i l => h i (by omega))]
  | succ k ih =>
    rw [face,face,ih (M:=tail M) (N:=tail N) (fun i z => h (i+1) (by omega))]

theorem preserve (M : Key) (q : Panel) (y : Row) (m k L : Nat) (v : Word) :
    face m k M v=face m k (patch M q y m (k+v.length) L) v := by
  apply faceEq
  intro i l
  rw [patch,if_neg (by omega)]

theorem read (h : Past.Retains q (q.stream s) y K) (g : Agrees q m s K M)
    (b : k≤K) (d : Bool) (w : Word) (l : m≤k+(d::w).length)
    (a : k<m → mask q m s k=d) : head q y (face m k M (d::w))=d := by
  rw [h.head (by rw [(parse m k M _ l).1];exact b),head,readAt,(parse m k M _ l).1]
  obtain ⟨u,r,p⟩ := balance (m-k) (drop M k) d w (fun z => (g k b).trans (a (by omega)))
  have c : face m k M (d::w)+8^k+base m=2*8^k*u := by
    rw [Nat.add_right_comm,phase,←Nat.mul_succ,Nat.succ_eq_add_one,r,Nat.mul_comm 2 (8^k),
      Nat.mul_assoc]
  rw [at_phase q _ _ _ _ _ c,←g k b]
  exact p

end Rule30.QueueVeto.Rekey
