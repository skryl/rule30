import Rule30.Quad.TapMachine

/-!
The finite input is copied without modification after a fixed guard.
One common periodic left tail and one blank right tail suffice for
every input. A finite-state bound on the cutoff and period transfers
from the existing stationary controller.
-/
namespace Rule30.Quad.Tap
open Compact (processor alarm)
open Plan.Packed (pack pack_bit pack_lt)

def Periodic (k p : Nat) := ∀ j≤-(k:Int), seed 0 (j-p)=seed 0 j

theorem propagate {x : Row} {a p : Nat}
    (h : ∀ j≤-(a:Int), x (j-p)=x j) (t : Nat) :
    ∀ j≤-(a:Int)-t, run x t (j-p)=run x t j := by
  induction t with
  | zero => simpa [run]
  | succ t ih =>
    intro j hj
    rw [run,Rule30.step,Rule30.step,show j-↑p-1=j-1-↑p by omega,
      show j-↑p+1=j+1-↑p by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem period : ∃ k p : Nat, 0<p ∧
    k+p≤(Station.device processor).state.count+16 ∧ Periodic k p := by
  obtain ⟨a,p,hp,le,v⟩ := Station.tail processor
  have w := expose (Station.prepared processor true 0)
  have q := propagate (v true 0).1 16
  refine ⟨a+16,p,hp,by omega,?_⟩
  intro j hj
  rw [(prepared 0).same w _ (by omega),(prepared 0).same w j (by omega)]
  exact q j (by omega)

def bits (w : List Bool) := pack (fun i => w[i]?.getD false) w.length

theorem bits_read (w : List Bool) (i : Nat) (lt : i<w.length) :
    seed (bits w) (15+↑i)=w[i] := by
  rw [←word,bits,pack_bit]
  simp [lt]

def header (k : Nat) := List.ofFn (fun i : Fin (k+14) => seed 0 (1-k+i.val))

def encoding (k p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => seed 0 (-↑k-i.val)),by simpa using hp⟩
  right := ⟨[false],by decide⟩
  start _ := 1-k
  data w := header k ++ w

private theorem wrap {k p : Nat} (hp : 0<p) (e : Periodic k p) (n : Nat) :
    seed 0 (-↑k-n)=seed 0 (-↑k-↑(n%p)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : n<p
    · rw [Nat.mod_eq_of_lt sm]
    have a := Nat.add_mod_right (n-p) p
    rw [Nat.sub_add_cancel (by omega)] at a
    rw [show -↑k-(n:Int) = -↑k-↑(n-p)-p by omega,e _ (by omega),
      ih (n-p) (by omega),←a]

theorem physical {k p : Nat} (hp : 0<p) (e : Periodic k p) (w : List Bool) :
    (encoding k p hp).row w=seed (bits w) := by
  funext j
  simp only [Encoding.row,encoding,header,List.length_append,List.length_ofFn]
  split
  · rename_i lo
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp e,show -(k:Int)-↑(1-↑k-j-1).toNat=j by omega]
    exact (prepared 0).same (prepared _) _ (by omega)
  split
  · simp only [List.get_eq_getElem]
    by_cases before : (j-(1-↑k)).toNat<k+14
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using before),List.getElem_ofFn,
        show 1-↑k+↑(j-(1-↑k)).toNat=j by omega]
      exact (prepared 0).same (prepared _) _ (by omega)
    rw [List.getElem_append_right (by simp only [List.length_ofFn];omega)]
    simp only [List.length_ofFn]
    have lt : (j-(1-↑k)).toNat-(k+14)<w.length := by omega
    rw [←bits_read w _ lt,show (15:Int)+↑((j-(1-↑k)).toNat-(k+14))=j by omega]
  have hi : (bits w).testBit (j-15).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt _ _)
      (Nat.pow_le_pow_right (show 0<2 by decide) (show w.length≤(j-15).toNat by omega)))
  have bit : seed (bits w) j=false := by
    rw [show j=15+↑(j-15).toNat by omega,←word,hi]
  rw [bit]
  simp [Period.read]

theorem encoded : ∃ k p : Nat, ∃ hp : 0<p,
    k+p≤(Station.device processor).state.count+16 ∧ ∀ w,
    (encoding k p hp).row w=seed (bits w) ∧
    (Halts next done (bits w) ↔ alarm.eventually ((encoding k p hp).row w)) := by
  obtain ⟨k,p,hp,le,e⟩ := period
  exact ⟨k,p,hp,le,fun w => ⟨physical hp e w,by rw [physical hp e,correct]⟩⟩

end Rule30.Quad.Tap
