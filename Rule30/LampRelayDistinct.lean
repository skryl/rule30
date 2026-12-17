import Rule30.LampRelayLayout
import Rule30.LampRelayPreimage

/-!
The dependence on distance of this receiver's left background is
essential. Two different distances cannot have equal left tails,
even allowing a separate shift and arbitrary cutoff for each.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (time positive)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000

private theorem different (j k t : Nat) (l : 8≤k) :
    ¬∀ i : Fin 7, (0x73:Nat).testBit ((j+i.val)%7)=wall t (k+i.val) := by
  have d : ∀ a b : Fin 7, ∀ c : Fin 8,
      ¬∀ i : Fin 7, (0x73:Nat).testBit ((a.val+i.val)%7)=wall c.val (8+b.val+i.val) :=
    by decide +kernel
  intro f
  apply d ⟨j%7,by omega⟩ ⟨(k-8)%7,by omega⟩ ⟨t%8,by omega⟩
  intro i
  simp only [wall,Nat.mod_mod]
  rw [show (j%7+i.val)%7=(j+i.val)%7 by omega,
    show slot (8+(k-8)%7+i.val)=slot (k+i.val) by unfold slot;repeat' first | omega | split]
  exact f i

private theorem cone {x y : Row} {d b : Int} (h : ∀ i≤b, x i=y (i+d)) (t : Nat)
    (i : Int) (l : i+↑t≤b) : run x t i=run y t (i+d) := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega),
      show i-1+d=i+d-1 by omega,show i+1+d=i+d+1 by omega]

theorem outside (n : Nat) (g : Fin 16) (a b : Bool) (u t : Nat)
    (i : Int) (l : i≤0) :
    run (initial n g a b u) (launch n+t) i=wall t (↑(station (choice g a b))-i:Int).toNat := by
  have h := congrFun (active n g a b u t) (i-↑(station (choice g a b)))
  have r := (ready n g a b u).phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at r
  rw [view,show ↑(station (choice g a b))+(i-↑(station (choice g a b)))=i by omega,
    r,left _ _ (by omega),show -(i-↑(station (choice g a b)))=↑(station (choice g a b))-i
      by omega] at h
  simp only [wall,Nat.mod_mod] at h ⊢
  exact h

theorem distinct {m n : Nat} (l : m<n) (f g : Fin 16) (a b c d : Bool)
    (u v : Nat) (z r : Int) :
    ¬∀ i≤z, initial n f a b u i=initial m g c d v (i+r) := by
  intro h
  let t := time n+10
  have w : launch m≤t := by unfold launch t time;omega
  let j := 28+t+z.natAbs+r.natAbs
  let k := (↑(station (choice g c d))+(j:Int)-r).toNat
  apply different j k (t-launch m) (by unfold k j;omega)
  intro i
  have e := cone h t (-↑(j+i.val)) (by unfold j;omega)
  have y := Preimage.western n f a b u (j+i.val) (by unfold j;omega)
  rw [←y,e,show t=launch m+(t-launch m) by omega,outside _ _ _ _ _ _ _ (by unfold j;omega)]
  congr 1
  · omega
  unfold k j
  omega

theorem distinctInput {m n : Nat} (l : m<n) (f g : Fin 16) (a b c d : Bool)
    (u v : Nat) (z r : Int) :
    ¬∀ i≤z, input n f a b u i=input m g c d v (i+r) := by
  intro h
  let b₁ : Int := station (positive f)
  let b₂ : Int := station (positive g)
  apply distinct l f g a b c d u v (z+b₁) (b₂+r-b₁)
  intro i j
  have e := h (i-b₁) (by omega)
  change initial n f a b u (b₁+(i-b₁))=initial m g c d v (b₂+(i-b₁+r)) at e
  rw [show b₁+(i-b₁)=i by omega,show b₂+(i-b₁+r)=i+(b₂+r-b₁) by omega] at e
  exact e

end Rule30.Quick.LampRelay
