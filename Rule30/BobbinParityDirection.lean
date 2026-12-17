import Rule30.BobbinParityDegree

/-! An odd Boolean table distinguishes every nonzero XOR mask on some pair of inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

def Shift (mask : Nat → Bool) (k : Nat) (u v : Word) :=
  u.length=k ∧ v.length=k ∧ ∀ i<k,lookup v i=(lookup u i ^^ mask i)

variable {mask : Nat → Bool} {f : Word → Bool}

theorem Shift.snoc (h : Shift mask k u v) (z : Bool) :
    Shift mask (k+1) (u++[z]) (v++[z ^^ mask k]) := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨by simp [p],by simp [q],?_⟩
  intro i l
  by_cases b : i<k
  · rw [lookup,lookup,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    exact h i b
  rw [show i=k by omega,lookup,lookup,List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),p,q,Nat.sub_self]
  rfl

theorem direction (h : mixed k f=true) (p : ∃ i<k,mask i=true) :
    ∃ u v,Shift mask k u v ∧ f u=false ∧ f v=true := by
  have step (n : Nat) (g : Word → Bool) (q : mixed n g=true)
      (r : ∃ i<n,mask i=true) : ∃ u v,Shift mask n u v ∧ g u≠g v := by
    induction n generalizing g with
    | zero => obtain ⟨i,l,_⟩ := r;omega
    | succ n ih =>
      rw [mixed] at q
      by_cases low : ∃ i<n,mask i=true
      · obtain ⟨u,v,h,e⟩ := ih _ q low
        have t : ∃ z : Bool,g (u++[z])≠g (v++[z ^^ mask n]) := by
          by_cases a : g (u++[false])=g (v++[false ^^ mask n])
          · refine ⟨true,fun b => e ?_⟩
            rw [a,b]
            cases mask n <;> simp [Bool.xor_comm]
          exact ⟨false,a⟩
        obtain ⟨z,f⟩ := t
        exact ⟨_,_,h.snoc z,f⟩
      obtain ⟨w,l,z⟩ := RawCounter.occurs q
      have u : Shift mask n w w := by
        refine ⟨l,l,fun i b => ?_⟩
        rw [Bool.eq_false_iff.mpr (fun e => low ⟨i,b,e⟩),Bool.xor_false]
      obtain ⟨i,b,f⟩ := r
      have g' : i=n := by
        by_cases l : i<n
        · exact False.elim (low ⟨i,l,f⟩)
        omega
      rw [g'] at f
      have h := u.snoc false
      rw [f,Bool.false_xor] at h
      exact ⟨_,_,h,fun e => by rw [e,Bool.xor_self] at z;contradiction⟩
  obtain ⟨u,v,l,e⟩ := step k f h p
  cases a : f u with
  | false => exact ⟨u,v,l,a,by rw [a] at e;cases h' : f v <;> first |rfl|exact False.elim (e h'.symm)⟩
  | true =>
    have q : Shift mask k v u := by
      refine ⟨l.2.1,l.1,fun i b => ?_⟩
      rw [l.2.2 i b]
      simp
    exact ⟨v,u,q,by rw [a] at e;exact Bool.eq_false_iff.mpr (Ne.symm e),a⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
