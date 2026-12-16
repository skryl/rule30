import Rule30.TagRelayApexSustain
import Rule30.TagRelayApexFeedbackFlight

/-! A merged loop inherits the physical timing, using its unedited
state sequence for arbitrary interleavings of packet loss. -/
namespace Rule30.TagRelay.Apex.Sustain.Loop
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rule30.Packet (Has)
open HiddenTile.Fir (view)

abbrev atTick (L : Loop) := L.core.atTick
abbrev trial (L : Loop) := L.core.trial
abbrev origin (L : Loop) := L.core.origin
abbrev generated (L : Loop) := L.core.generated

variable (L : Loop) {x : Row} {i : Nibble} {t : Nat}

theorem long : 2066<L.visit :=
  L.core.long

theorem unedited (x : Row) (t : Nat) : L.trial x (fun _ => .pass) t=run x t :=
  L.core.unedited x t

theorem off (e : Faults) (n : Nat) (h : t≤L.visit) (p : t≠2066) :
    L.atTick e (L.visit*n+t)=.pass :=
  L.core.off e n h p

theorem before (x : Row) (e : Faults) (n : Nat) (l : t<2066) :
    L.trial x e (L.visit*n+t)=run (L.origin x e n) t :=
  L.core.before x e n l

theorem produced (x : Row) (e : Faults) (n : Nat) :
    L.generated x e n=run (L.origin x e n) 2066 :=
  L.core.produced x e n

theorem cleared (x : Row) (e : Faults) (n : Nat) :
    L.trial x e (L.visit*n+2066)=Guardian.clear (e n) (L.generated x e n) :=
  L.core.cleared x e n

theorem after (x : Row) (e : Faults) (n : Nat) (l : t≤Loss.remaining L.k) :
    L.trial x e (L.visit*n+(2066+t))=
      run (Guardian.clear (e n) (run (L.origin x e n) 2066)) t :=
  L.core.after x e n l

theorem boundary (g : L.Prepared x i) (e : Faults) (n : Nat) :
    L.Prepared (L.origin x e n) (L.position i n) := by
  simpa only [L.independent] using L.core.boundary g e n

theorem emission (g : L.Prepared x i) (e : Faults) (n : Nat) :
    Has (L.generated x e n) (-877) 4 (if L.position i n=5 then 6 else 0) := by
  simpa only [L.independent] using L.core.emission g e n

theorem received (g : L.Prepared x i) (e : Faults) (n : Nat) :
    Has (L.trial x e (L.visit*n+2066)) (-877) 4 (Guardian.packet (L.position i n) (e n)) := by
  simpa only [L.independent] using L.core.received g e n

theorem message (g : L.Prepared x i) (e : Faults) (n : Nat) :
    Has (view (L.trial x e (L.visit*n+(3522+10*distance L.k))) (↑(distance L.k)-1182))
      0 38 (Apex.message (arriving (L.position i n) (e n))) := by
  simpa only [L.independent] using L.core.message g e n

end Rule30.TagRelay.Apex.Sustain.Loop
