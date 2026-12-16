import Rule30.CompassBellApertureSevenSoundPortRivetEncoreBranches

/-! The restored row after losing the first signal is exactly
the unedited Reprise row at the same age. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Encore
open Reprise.Compact (low root change)
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 4096
set_option maxRecDepth 3500

private theorem equality :
    Ray.walk patch 124=Ray.walk Reprise.Compact.patch 124 ^^^ 2^2177 :=
  by decide +kernel

variable (n : Nat)

theorem gateAt : low n+↑(124:Nat)+↑(2177:Nat)=gate n := by
  unfold gate Reprise.Compact.root
  omega

theorem at124 :
    run (bare n) 124=Sentry.flip (run (Reprise.Compact.seed n) 124) (gate n) := by
  let x := run (bare n) 124
  let y := Sentry.flip (run (Reprise.Compact.seed n) 124) (gate n)
  have e (i : Int) (h : low n+↑(124:Nat)≤i) : x i=y i := by
    obtain ⟨j,u⟩ : ∃j : Nat,i=low n+↑(124:Nat)+↑j :=
      ⟨(i-low n-124).toNat,by omega⟩
    have q := Fork.switch (Fork.advance (Reprise.Compact.surface n) 124) 2177
    rw [gateAt] at q
    unfold x y
    rw [u,Fork.advance (surface n),equality,q]
  have west (i : Int) (h : i≤Reprise.Compact.wall n) :
      run x 792 i=run y 792 i := by
    have a : run x 792 i=run (Reprise.Compact.seed n) 916 i := by
      unfold x
      rw [←run_add,show 124+792=916 from rfl]
      rw [show i=Reprise.Compact.wall n-↑(Reprise.Compact.wall n-i).toNat by omega,
        rear,Reprise.Compact.landed]
    rw [a,show 916=124+792 from rfl,run_add]
    apply light_cone
    intro j _ l
    unfold y
    rw [Sentry.flip,Tower.trial,if_neg (by unfold gate Reprise.Compact.root Reprise.Compact.low;omega)]
  change x=y
  apply Classical.byContradiction
  intro d
  obtain ⟨i,f⟩ := exists_rightmost (r:=low n+↑(124:Nat)-1) d (fun j h=>e _ (by omega))
  have q : i<low n+↑(124:Nat) :=
    Int.lt_of_not_ge (fun h=>f.1 (e i h))
  exact (f.after 792).1 (west _ (by unfold Reprise.Compact.low at q;omega))

theorem firstLost :
    (∀t<124,miss n t=run (bare n) t) ∧
    miss n 124=Sentry.flip (run (bare n) 124) (gate n) := by
  refine ⟨fun _ l=>if_pos l,?_⟩
  rw [miss,change,if_neg (by decide),Nat.sub_self,run,gateAt]

theorem restored (t : Nat) (l : 124≤t) :
    miss n t=run (Reprise.Compact.seed n) t := by
  have q := ((beginAt n).advance 124).switch 2177 (by decide)
  have h : miss n (124+(t-124))=run (miss n 124) (t-124) := q.later _
  rw [(firstLost n).2,at124] at h
  have f (x : Row) (p : Int) : Sentry.flip (Sentry.flip x p) p=x := by
    funext i
    by_cases a : i=p
    · subst i;simp [Sentry.flip,Tower.trial]
    simp [Sentry.flip,Tower.trial,a]
  rw [f,←run_add,show 124+(t-124)=t by omega] at h
  exact h

end Encore

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
