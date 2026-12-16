import Rule30.PentaReedDigits

/-! The one external clock includes its own next request at low
significance and an octal copy of the updated queue date above it. -/
namespace Rule30.Penta.Reed
open Veil
open HiddenTile.Ivy
open Fifo (Word)
set_option Elab.async false

def radix (p : CTS.Program) := (List.ofFn p.rules).flatten.length+1
theorem positive (p : CTS.Program) : 0<radix p := Nat.succ_pos _

private theorem part {v : Word} {xs : List Word} (h : v∈xs) :
    v.length≤xs.flatten.length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h;omega

theorem fits (p : CTS.Program) (k : Nat) :
    (Fifo.table p k).length<radix p := by
  apply Nat.lt_succ_of_le
  apply part
  exact List.mem_ofFn.mpr ⟨Fifo.cursor p k,rfl⟩

theorem ample (p : CTS.Program) (k : Nat) (d : Bool) :
    (issue p k d).length<radix p := by
  cases d
  · exact positive _
  · exact fits _ _

def shifted (T : Nat) := T+8^(cursor T)
def residue (T r : Nat) := if r=0 then shifted T else due (origin T) (width T) 1
def pack (p : CTS.Program) (T r : Nat) :=
  join (width T+1) (2*(r+radix p*T)) (residue T r)

def high (t : Nat) := t/8^(gap t+1)
def date (p : CTS.Program) (t : Nat) := high t/2/radix p
def left (p : CTS.Program) (t : Nat) := high t/2%radix p

def Valid (T : Nat) := ∃ m k M w, m≤k+List.length w ∧ T=face m k M w

theorem shift (m k : Nat) (M : Key) (w : Word) (l : m≤k+w.length) :
    shifted (face m k M w)=face m k M w+8^k := by
  rw [shifted,(parse m k M w l).1]

theorem spent (m k : Nat) (M : Key) : Clean k (Veil.face m k M []) := by
  induction k generalizing m M with
  | zero => exact blank
  | succ k ih =>
    rw [Veil.face]
    have := odd_price m
    exact (ih (m-1) (tail M)).cons (by omega) (by omega)

theorem loose {T r : Nat} (a : Valid T) : residue T r < 8^(width T+1) := by
  obtain ⟨m,k,M,w,l,rfl⟩ := a
  obtain ⟨_,b,c⟩ := parse m k M w l
  rw [residue,b,c,shift _ _ _ _ l]
  split
  · have := small m k M w
    have : 8^k≤8^(k+w.length) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ];omega
  · exact (Reed.mask _ _ l).1

theorem clean (m k r : Nat) (M : Key) (w : Word) (l : m≤k+w.length)
    (g : r=0 → w≠[]) :
    Clean (width (face m k M w)+1) (residue (face m k M w) r) := by
  obtain ⟨_,b,c⟩ := parse m k M w l
  rw [residue,b,c,shift _ _ _ _ l]
  split
  · rename_i h
    have a := ready m k M w
    rw [off,if_neg (g h)] at a
    exact a
  · exact Reed.mask _ _ l

theorem decode (p : CTS.Program) {T r : Nat}
    (a : Clean (width T+1) (residue T r)) (l : r<radix p) :
    date p (pack p T r)=T ∧ left p (pack p T r)=r := by
  rw [date,left,high,pack,number a,Nat.mul_div_cancel_left _ (by decide),
    Nat.add_mul_div_left _ _ (positive p),Nat.div_eq_of_lt l,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem newer (p : CTS.Program) {T U r : Nat} (a : Valid T) (g : T<U)
    (h : width T≤width U) (l : r<radix p) (s : Nat) :
    pack p T r<pack p U s := by
  have v := Nat.mul_le_mul_left (radix p) (show T+1≤U from g)
  rw [Nat.mul_succ] at v
  exact ordered (loose a) (by omega) (by omega) _

theorem lower (p : CTS.Program) (T r : Nat) :
    pack p T r%8=residue T r%8 := by
  rw [pack,join,Nat.pow_succ,Nat.mul_comm (8^_),Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem due_low (m e : Nat) (h : m≤e) : due m e 1%8≠0 := by
  cases e with
  | zero => rw [show m=0 by omega];decide
  | succ e =>
    rw [due_succ m e h,Nat.add_mul_mod_self_left]
    have := odd_price m
    omega

theorem live (p : CTS.Program) (m k r : Nat) (M : Key) (w : Word)
    (m0 : 0<m) (l : m≤k+w.length) : pack p (face m k M w) r%8≠0 := by
  obtain ⟨_,b,c⟩ := parse m k M w l
  rw [lower,residue,b,c,shift _ _ _ _ l]
  split
  · cases k with
    | zero =>
      cases w with
      | nil => simp at l;omega
      | cons d w =>
        rw [Veil.face,paint,Nat.pow_zero]
        have := zero_slot m M d
        omega
    | succ k =>
      rw [Veil.face]
      have := odd_price m
      rw [Nat.pow_succ]
      omega
  · exact due_low _ _ l

end Rule30.Penta.Reed
