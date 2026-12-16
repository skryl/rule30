import Rule30.CopperGuardSharpRead

/-! The observer checks every possible displacement and
recovers the first report with no false earlier starts. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

variable {x : Row} {t n k : Nat} {i s a : Int}

theorem snapshot :
    inspect n (record x i t)=true ↔ Match (run x t) (i-↑n) i := by
  rw [inspect,decide_eq_true_eq]
  constructor
  · intro g
    obtain ⟨d,f⟩ := Classical.not_forall.mp g
    obtain ⟨l,p⟩ := Classical.not_not.mp f
    refine ⟨i-↑d.val,by omega,by omega,?_⟩
    intro j w y
    have u := p ⟨(i-j).toNat,by omega⟩ (by dsimp;omega)
    dsimp only at u
    rw [value,Nat.add_zero,show i-↑(i-j).toNat=j by omega,
      show (↑d.val:Int)-↑(i-j).toNat=j-(i-↑d.val) by omega] at u
    exact u
  rintro ⟨b,l,w,e⟩ g
  apply g ⟨(i-b).toNat,by omega⟩
  refine ⟨by dsimp;omega,?_⟩
  intro j y
  dsimp only at y ⊢
  rw [value,Nat.add_zero,e _ (by omega) (by omega)]
  congr 1;omega

theorem quiet (h : Ready x a) (l : s≤a) (e : ∀j,11*j≤t → ¬Low x a j) :
    ¬Match (run x t) s i := by
  have g := before (k:=t/11) h (fun j c => e j (by omega))
  have r := e (t/11) (by omega)
  have w := hold g.1 (fun f => r (g.2.1.mp f)) (t:=t%11) (by omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at w
  apply excluded (t:=t%11) ⟨w,?_⟩ (by omega) l
  intro q
  unfold Low at r
  rw [show 11*(t/11)=t by omega] at r
  simpa using r

theorem first (h : Ready x a) (e : FirstLow x a k) (l : i-↑n≤a) (w : a+3≤i) :
    inspect n (record x i (11*k))=true ∧ ∀t<11*k,inspect n (record x i t)≠true := by
  refine ⟨snapshot.mpr ⟨a,l,w,genuine (before h e.2) e.1⟩,?_⟩
  intro t u y
  exact quiet h l (t:=t) (fun j g => e.2 j (by omega)) (snapshot.mp y)

end Rule30.Copper.GuardSharp
