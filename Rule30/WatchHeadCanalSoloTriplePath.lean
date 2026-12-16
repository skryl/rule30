import Rule30.WatchHeadCanalSoloTripleBound

/-! A finite certificate for one truth-table entry. Arbitrary
eastern continuations are handled by an exact extension check at
each edge, until a launch or a permanent quiet lock is forced. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)

def validStep (n w m : Nat) := decide (32≤n) && Armed.openAt w &&
  Steer.Cone.test 22 (Edge.tail w n) 11 (m+12-n) &&
  agree (m+12-n) (Packet.evolve (Edge.tail w n) 11) (rawStep w >>> (n-12))

variable {x : Row} {j : Int} {n w m : Nat}

theorem nextStep (h : Prefix x j n w) (e : validStep n w m=true) :
    Prefix (run x 11) (j+1) m (rawStep w) := by
  simp only [validStep,Bool.and_eq_true,decide_eq_true_eq] at e
  have l := e.1.1.1
  have west : ∀i<j+1,run x 11 i=Steer.wall (j+1) i := by
    have q := e.1.1.2
    rw [Armed.openAt,Bool.or_eq_true] at q
    rcases q with a|a
    · exact (Wait.stepCone h l a).west
    obtain ⟨_,_,r⟩ := (h.shorten l a).next Armed.branchB
    exact r.west
  have p : Has x (j-22) 22 0xc2ce6 := by
    intro i hi
    rw [h.west _ (by omega),Steer.wall,show j-22+↑i-j=↑i-22 by omega]
    exact (show ∀i : Fin 22,(0xc2ce6:Nat).testBit i.val=Steer.base (↑i.val-22)
      by decide +kernel) ⟨i,hi⟩
  have q := h.packet
  rw [show j=j-22+↑(22:Nat) by omega] at q
  have f := (p.append q).after 11 (m:=12+(n-12)) (by omega)
  have cut : Has x (j+↑n-22) 22 (Edge.tail w n) := by
    intro i hi
    rw [Edge.tail,Nat.testBit_shiftRight,h.packet _ (by omega)]
    congr 1;omega
  have upper := (Steer.Cone.sound cut e.1.2).replace (Nat.le_refl _) e.2
  refine ⟨west,?_⟩
  intro i hi
  by_cases u : i<n-12
  · rw [rawStep,Nat.testBit_shiftRight,f _ (by omega)]
    congr 1;omega
  have a := upper (i-(n-12)) (by omega)
  rw [Nat.testBit_shiftRight,show n-12+(i-(n-12))=i by omega,
    show j+↑n-22+↑(11:Nat)+↑(i-(n-12))=j+1+↑i by omega] at a
  exact a

def proofPath (b : Bool) : Nat → Nat → List Nat → Bool
  | n,w,[] => if b then decide (35≤n) && agree 35 w (Retry.slot true)
    else decide (32≤n) && agree 32 w closed
  | n,w,m::ls => validStep n w m && proofPath b m (rawStep w) ls

theorem certify {b : Bool} {ls : List Nat} (h : Prefix x j n w) (l : 137≤j)
    (v : proofPath b n w ls=true) : if b then Alarm x else Quiet x j := by
  induction ls generalizing x j n w with
  | nil =>
    cases b <;> simp only [proofPath,Bool.false_eq_true,if_false,if_true,
      Bool.and_eq_true,decide_eq_true_eq] at v ⊢
    · have p := h.shorten v.1 v.2
      exact Gate.quiet _ _ (by omega : 11≤j) ⟨p.west,p.packet⟩
    exact Retry.Ready.report (h.shorten v.1 v.2) l
  | cons m ls ih =>
    rw [proofPath,Bool.and_eq_true] at v
    have q := ih (nextStep h v.1) (by omega) v.2
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at q ⊢
    · intro t
      by_cases u : t<11
      · exact h.shield t 0 (by omega)
      have p := q (t-11)
      rw [←run_add,show 11+(t-11)=t by omega] at p
      rw [p];unfold beatAt Steer.wall Steer.base;congr 2;omega
    exact Retry.later q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
