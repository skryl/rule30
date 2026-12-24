import Rule30.CouplerStripeDockMarker
import Rule30.CouplerStripeDockCompare
import Rule30.CouplerStripeDockPath

/-! Two exact messages on one fixed moving six-cell window. A
silent input never gives either. The first message identifies the
physical branch of a comparison, with no sampling schedule. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem forever (m : Nat) :
    let x := field (quiet pair) m
    Growing x ∧ Tail x background (edge m 0) ∧
    ∀j,Countdown (current x (shift (spacing m) j)) m true := by
  have g := silentGrowth pair m
  exact ⟨g.1,g.2,defaults (sufficient _ _)⟩

theorem absent (t : Nat) : ¬Hit (label (field (quiet pair) 0) t) :=
  noLabel rfl rfl (always pair 0 (14+t) (by omega)) t (by omega)

theorem detector (q : Nat) :
    let i : Int := 34+12288*↑q
    let t := 20+6144*q
    let x := field (quiet pair) 0
    let y := field (emit pair (1024*q)) 0
    x i=false ∧ (∀j,y j=if j=i then true else x j) ∧
    Marker y t (true,false) ∧
    Program y 0 1024 q (1024*q+2) pair (true,false) := by
  let p := emit pair (1024*q)
  have e : First (Relay.tail p 0) (slot 1024 q) := marked _ _
  have g := issue (show p 0=pair by rfl) e compact
  have u : p (0+1+slot 1024 q)=(true,false) := by
    unfold p slot
    rw [emit,if_neg (by omega),decide_eq_true (by omega)]
  rw [u] at g
  dsimp only
  rw [show (34:Int)+12288*↑q=remote 0 (1024*q) by unfold remote;rw [originAt];omega]
  refine ⟨?_,one _ _ _,g,active compact q⟩
  rw [remote,(literal _ _ _).1,quiet,if_neg (by omega)]

theorem witness {x : Row} {t : Nat} {s : Bits} (h : Marker x t s) :
    Hit (label x t) ∧ (∀i<t,¬Hit (label x i)) ∧
    (∀d≤8,moved x t d ↔ (if label x t=18 then 4 else 8)≤d) := by
  refine ⟨?_,h.early,fun d l => ?_⟩
  · rw [h.seen,labelOf]
    unfold Hit
    split <;> simp
  rw [h.exit _ l,h.seen,h.bit,labelOf]
  cases s.1 <;> rfl

theorem comparison (a b : Nat) :
    let q := min a b
    let x := cmp pair 0 1024 a b
    let s := (decide (a≤b),decide (b≤a))
    Program x 0 1024 q (1024*max a b+2) pair s ∧
    Marker x (20+6144*q) s ∧
    ∀j : Nat,let i : Int := 34+12288*↑j; x i=decide (j=a) ∧ x (i+1)=decide (j=b) := by
  obtain ⟨h,e⟩ := first compact a b
  have g := issue (show code pair 1024 a b 0=pair by rfl) h compact
  rw [e] at g
  refine ⟨compare compact _ _,g,?_⟩
  intro j
  dsimp only
  rw [show (34:Int)+12288*↑j=remote 0 (1024*j) by unfold remote;rw [originAt];omega]
  exact pins compact _ _ _

end Rule30.WriteChain.Dock
