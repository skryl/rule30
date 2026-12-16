import Rule30.CompassBellApertureSevenSoundPortRivetEncoreClock

/-! The first generated high controls the downstream high.
Removing the downstream signal leaves the later, freshly generated
launch intact including the entire parser check. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Encore
open Fast (Top Clock)
open Watched.Control.Motion.Vault (Ray.walk)
open Reprise.Compact (low root track change)
variable (n : Nat)

set_option maxRecDepth 5000
set_option exponentiation.threshold 4096

theorem causal :
    run (bare n) 124 (gate n)=true ∧ early n 124 (gate n)=false ∧
    run (row n false) 124 (gate n)=false ∧
    ∀i<gate n,run (bare n) 124 i=early n 124 i := by
  have h : Passage n (run (bare n)) 124 (Ray.walk patch 124) := (beginAt n).advance 124
  have g : Passage n (early n) 124 (Ray.walk (drop patch 98 2214) 26) :=
    (((beginAt n).advance 98).switch 2214 (by decide)).advance 26
  have f : Passage n (run (row n false)) 124 (Ray.walk off 124) := (neg n).advance 124
  rw [←gateAt,h.top,g.top,f.top]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i l
  by_cases a : i<low n+↑(124:Nat)
  · exact (g.shared 124 (by decide) i (by unfold Reprise.Compact.low at a;omega)).symm
  obtain ⟨j,u⟩ : ∃j : Nat,i=low n+↑(124:Nat)+↑j :=
    ⟨(i-low n-124).toNat,by omega⟩
  have v : j<2177 := by omega
  have e : Ray.walk patch 124 % 2^2177=Ray.walk (drop patch 98 2214) 26 % 2^2177 :=
    by decide +kernel
  rw [u,h.top,g.top]
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and] using
    congrArg (fun z:Nat=>z.testBit j) e

theorem points :
    early n 98=Sentry.flip (run (bare n) 98) (head n) ∧
    later n 882=Sentry.flip (run (bare n) 882) (child n) ∧
    both n 882=Sentry.flip (miss n 882) (child n) := by
  have a : low n+↑(98:Nat)+↑(2214:Nat)=head n := by unfold head Reprise.Compact.root;omega
  have b : low n+↑(882:Nat)+↑(2199:Nat)=child n := by unfold child Reprise.Compact.root;omega
  simp only [early,later,both,change,if_neg (show ¬98<98 by decide),if_neg (show ¬882<882 by decide),Nat.sub_self,run,a,b,and_self]

theorem intact (t : Nat) (i : Int) (h : root n-22<i) :
    track (miss n) t i=track (run (bare n)) t i := by
  by_cases l : t<124
  · rw [track,track,(firstLost n).1 _ l]
  rw [track,track,restored n _ (by omega)]
  exact (Pin.east (east n) t _ (by omega)).symm

set_option maxRecDepth 19000 in
set_option maxHeartbeats 4000000 in
private theorem precision : (sender n true).tap 12=root n-12 := by
  have a : Top (sender n true).x (low n+↑(2187:Nat)) (patch >>> 2187) := (surface n).higher _
  have h := (sender n true).locate a 12 (by
    rw [show (sender n true).P=2 by rfl]
    decide +kernel)
  rw [h]
  unfold root
  omega

theorem preserved :
    let c := sender n true
    c.parse (track (miss n) 882) 6 [true]=true ∧
      track (miss n) 882 (c.tap 7)=true := by
  let c := sender n true
  have p : c.parse (track (run (bare n)) 882) 6 [true]=true := (command n 2).1
  have e : c.tap (Fast.precision 6 [true])=root n-12 := precision n
  refine ⟨?_,?_⟩
  · rw [Clock.parse,Clock.check,Clock.band] at p ⊢
    intro i a l
    rw [e] at a
    rw [intact _ _ _ (by omega)]
    exact p i (by rw [e];omega) l
  rw [(taps n true).2.2,show (if true then 0 else 5 : Nat)=0 from rfl,
    Int.natCast_zero,Int.add_zero,intact _ _ _ (by omega)]
  exact (contacts n true).2.2

end Encore

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
