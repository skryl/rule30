import Rule30.Carrier

/-! Seven-tick temporal words on ordinary moving sites. A high on
the middle input erases dependence on the old site to its east. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def bit (w t : Nat) := w.testBit (t%7)
def roll (w : Nat) := (w >>> 1) ||| ((w%2) <<< 6)

def Rule (a b c : Nat) := roll c=(a ^^^ (b ||| c))
instance (a b c : Nat) : Decidable (Rule a b c) := by unfold Rule;infer_instance

theorem zero (t : Nat) : bit 0 t=false := by simp [bit]

theorem later (w t : Nat) : bit w (t+7)=bit w t := by
  rw [bit,bit,show (t+7)%7=t%7 by omega]

theorem rollAt (w : Nat) (l : w<128) (t : Nat) :
    (roll w).testBit (t%7)=bit w (t+1) := by
  have a (v : Fin 128) (i : Fin 7) :
      (roll v.val).testBit i.val=v.val.testBit ((i.val+1)%7) := by
    decide +revert +kernel
  have z := a ⟨w,l⟩ ⟨t%7,by omega⟩
  change (roll w).testBit (t%7)=w.testBit ((t%7+1)%7) at z
  rwa [bit,show (t+1)%7=(t%7+1)%7 by omega]

theorem Rule.ticks {a b c : Nat} (h : Rule a b c) (l : c<128) (t : Nat) :
    bit c (t+1)=localRule (bit a t) (bit b t) (bit c t) := by
  rw [←rollAt _ l,h,Nat.testBit_xor,Nat.testBit_or]
  rfl

theorem high (w : Nat) (h : 0<w) (l : w<128) (t : Nat) :
    ∃i,t≤i ∧ i<t+7 ∧ bit w i=true := by
  have a (x : Fin 128) : 0<x.val → ¬∀i : Fin 7,x.val.testBit i.val≠true := by
    decide +revert +kernel
  obtain ⟨i,g⟩ : ∃i : Fin 7,w.testBit i.val=true :=
    Classical.byContradiction fun e => a ⟨w,l⟩ h (fun i z => e ⟨i,z⟩)
  exact ⟨t+(i.val+7-t%7)%7,by omega,by omega,by
    rw [bit,show (t+(i.val+7-t%7)%7)%7=i.val by omega];exact g⟩

def Wave (x : Row) (k : Int) (s w : Nat) := ∀t,s≤t → ray x t k=bit w t
def Station (x : Row) (k : Int) (s w : Nat) := Wave x (k-1) s 0 ∧ Wave x k s w

variable {x : Row} {k : Int} {a b c s v : Nat}

theorem Wave.wait (h : Wave x k s a) (d : s≤v) : Wave x k v a :=
  fun t l => h t (Nat.le_trans d l)

theorem renew (u : Wave x (k-2) s a) (v : Wave x (k-1) s b)
    (f : Rule a b c) (d : c<128) (z : ray x s k=bit c s) : Wave x k s c := by
  intro t l
  induction l with
  | refl => exact z
  | step p ih =>
    rename_i t
    rw [Carrier.advance,u t p,v t p,ih,f.ticks d]

theorem force (u : Wave x (k-2) s a) (v : Wave x (k-1) s b)
    (f : Rule a b c) (d : c<128) (g : 0<b) (e : b<128) :
    Wave x k (s+7) c := by
  obtain ⟨i,l,r,w⟩ := high b g e s
  have z : ray x (i+1) k=bit c (i+1) := by
    rw [Carrier.advance,u i l,v i l,f.ticks d,w]
    simp [localRule]
  exact (renew (u.wait (by omega)) (v.wait (by omega)) f d z).wait (by omega)

end Rule30.WriteChain.Switch
