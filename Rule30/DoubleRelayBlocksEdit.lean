import Rule30.DoubleRelayBlocksContact

/-!
Any chosen sign can be reversed. Both continuations of a live
transfer read the same block plan from all subsequent physical
headers. They run the same two-counter machine on opposite Y
lows. The retained column history includes the crossing pair.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Fixed (Bits)
open Wire (Tape At flow site)
open Recurrent (toggle)

def delay : Bits → Bits → Nat
  | [],_ => 0
  | _::pre,bs => ticks (pre++bs).length+delay pre bs

variable {m u : Nat} {x : Row} {b q r : Bool} {bs : Bits} {ds : Tape}

theorem walk (p : Bits) (h : At m x (deck (p++bs)) q) :
    At m (run x (delay p bs)) (deck bs) (mix (tm (value p)) q) := by
  induction p generalizing x q with
  | nil => rw [value,tm,dif_pos rfl];exact h
  | cons c p ih =>
    rw [List.cons_append] at h
    rw [delay,run_add,Fixed.addBit,commute c (tm (value p)),assoc]
    exact ih (resume h)

theorem branch (h : At m x (deck (b::bs)) q) (l : 0<value bs) :
    let s := site m (width bs.length)
    let r := mix b q
    let y := run x (ticks bs.length)
    let v := run (flip m bs.length x) (2+gap bs.length)
    read y s bs.length=read v s bs.length ∧
    y s=r ∧ v s=(!r) ∧
    Program (begin 0 (sum (value bs) r)) (observe y s bs.length)
      (final (mix (tm (value bs)) r)) ∧
    Program (begin 0 (sum (value bs) (!r))) (observe v s bs.length)
      (final (!mix (tm (value bs)) r)) := by
  have a := resume h
  have f := skipBack (reverse h)
  rw [←run_add] at f
  have c := a.bit
  have d := f.bit
  rw [length] at c d
  refine ⟨(controller a).trans (controller f).symm,c,d,?_⟩
  cases bs with
  | nil => rw [value] at l;omega
  | cons e es =>
    have both {z : Row} {t : Bool} (u : At m z (deck (e::es)) t) :
        Program (begin 0 (sum (value (e::es)) t))
          (observe z (site m (width (e::es).length)) (e::es).length)
          (final (mix (tm (value (e::es))) t)) := by
      have g := heard u
      rw [Fixed.addBit,commute t,value,show t.toNat+2*value (e::es)=sum (value (e::es)) t by
        unfold sum;omega] at g
      exact g
    exact ⟨both a,by rw [←complement (tm (value (e::es))) (mix b q)];exact both f⟩

theorem historyEdit (h : At m x ds q) (v : At m (run x u) (deck (b::bs)) r) :
    Window.History x (u+(stamp bs.length+24)) (port m bs.length+2)
      (!flow ds q) (Wire.time m ds.length) := by
  have a := middleAt v
  rw [←run_add] at a
  obtain ⟨l,p⟩ := synchronized h a
  rw [List.length_cons] at l
  apply Window.splice h.report (by unfold Wire.time;omega)
    (by unfold port Wire.site Window.center;have := Window.pinLarge (Wire.horizon m);omega)
  have f := a.forcedReport
  have d (k : Bool) : flow (rest bs) k=mix (tm (value bs)) k := by
    rw [rest,joined,backClear bs k,outcome]
  rw [Wire.copy,d,complement] at f
  rw [show Wire.time m ds.length-(u+(stamp bs.length+24))=
      2+13*(rest bs).length+Window.lag (Wire.horizon m) by unfold Wire.time;omega,
    ←p,flow,Wire.copy,d,run_add x u,←flip,aligned _ _ bs,←run_add]
  exact f

theorem intervention (p rs : Bits) (b q : Bool) :
    let m := width (p++b::rs).length
    let x := data (p++b::rs) q
    let j := port m rs.length
    let t := delay p (b::rs)+stamp rs.length
    let r := mix (tm (value p)) q
    run x t j=b ∧ run x t (j+18)=r ∧ run x (t+24) (j+2)=mix b r ∧
      run x (t+26) j=mix b r ∧
      Window.History x (t+24) (j+2) (!tm (value (q::(p++b::rs)))) (time (p++b::rs).length) := by
  have h := supply (p++b::rs) q
  have v := walk p h
  have a := historyEdit h v
  rw [outcome,length,commute _ q,←Fixed.addBit] at a
  dsimp only
  rw [Nat.add_assoc _ _ 24,Nat.add_assoc _ _ 26]
  have d := overwrite v
  rw [run_add _ (delay p _),run_add _ (delay p _),run_add _ (delay p _)]
  exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2,a⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
