import Rule30.CouplerStripeSelectBankVoteDepthWave

/-! The west-moving pair stays high from tick one up to the
first crossing. Which member falls gives the marker parity. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

structure Pins (x : Row) (p : Bool) : Prop where
  zero : x 0=true
  one : x 1=p
  two : x 2=false
  three : x 3=true
  four : x 4=true

variable {x : Row} {k t : Nat} {p a : Bool}

theorem pins (p : Bool) (n : Nat) : Pins (epoch p n) (bit p n) := by
  have h : ∀u : Bool,
      (word true u true true).testBit 0=true ∧ (word true u true true).testBit 1=u ∧
      (word true u true true).testBit 2=false ∧ (word true u true true).testBit 3=true ∧
      (word true u true true).testBit 4=true := by decide +kernel
  obtain ⟨b,c,d,e,f⟩ := h (bit p n)
  have u := ready p n
  exact ⟨(u 0).trans b,(u 1).trans c,(u 2).trans d,(u 3).trans e,(u 4).trans f⟩

theorem step0 (x : Row) (t : Nat) :
    ray x (t+1) 0=Rule30.localRule (ray x t (-2)) (ray x t (-1)) (ray x t 0) :=
  Carrier.advance x t 0

theorem step1 (x : Row) (t : Nat) :
    ray x (t+1) 1=Rule30.localRule (ray x t (-1)) (ray x t 0) (ray x t 1) :=
  Carrier.advance x t 1

theorem step2 (x : Row) (t : Nat) :
    ray x (t+1) 2=Rule30.localRule (ray x t 0) (ray x t 1) (ray x t 2) :=
  Carrier.advance x t 2

theorem step3 (x : Row) (t : Nat) :
    ray x (t+1) 3=Rule30.localRule (ray x t 1) (ray x t 2) (ray x t 3) :=
  Carrier.advance x t 3

theorem step4 (x : Row) (t : Nat) :
    ray x (t+1) 4=Rule30.localRule (ray x t 2) (ray x t 3) (ray x t 4) :=
  Carrier.advance x t 4

theorem step5 (x : Row) (t : Nat) :
    ray x (t+1) 5=Rule30.localRule (ray x t 3) (ray x t 4) (ray x t 5) :=
  Carrier.advance x t 5

theorem front (h : Pins x p) (g : Gap x k a) (l : t<k) :
    ray x t 0=true ∧ (0<t → ray x t 1=true) := by
  have f := nearSpot k a
  induction t with
  | zero =>
    refine ⟨?_,by omega⟩
    simpa [ray,Rule30.run] using h.zero
  | succ t ih =>
    have u := (ih (by omega)).1
    rw [step0,step1,
      blankBefore g t (-2) (by omega) (by omega),blankBefore g t (-1) (by omega) (by omega),u]
    simp [Rule30.localRule]

theorem hit (h : Pins x p) (g : Gap x k a) :
    ray x k 0=(a && bit (other x k) k) ∧ ray x k 1=(!a) := by
  have v := g.size
  obtain ⟨z,u⟩ := front h g (t:=k-1) (by omega)
  have y := u (by omega)
  have m := moving g (k-1) (by omega)
  have f := step0 x (k-1)
  have j := step1 x (k-1)
  rw [show k-1+1=k by omega] at f j
  cases a
  · have e : spot k false+2*↑(k-1:Nat)= -2 := by simp [spot];omega
    have w := blankBefore g (k-1) (-1) (by omega) (by decide)
    rw [e] at m
    rw [f,j,m,w,z,y]
    exact ⟨rfl,rfl⟩
  have e : spot k true+2*↑(k-1:Nat)= -1 := by simp [spot];omega
  rw [e] at m
  rw [j,m,z,y,second g]
  simp [Rule30.localRule]

end Rule30.WriteChain.Select.Bank.Vote.Depth
