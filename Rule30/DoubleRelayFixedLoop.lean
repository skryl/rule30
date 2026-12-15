import Rule30.DoubleRelayFixedTransfer

/-!
One sign at any input slot changes the same position two ticks
later and every later low digit. The receiver keeps the original
date and all earlier column samples.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At flow)
open Recurrent (toggle)

def wait (pre rs : Bits) := 13*(width (pre++rs).length-width rs.length)
def jump (w : Nat) := 2+65*cap w

variable {m u : Nat} {x z : Row} {b c q r : Bool} {bs pre rs : Bits} {ds : Tape}

theorem walk (pre : Bits) (h : At m x (schedule (pre++rs)) q) :
    At m (run x (wait pre rs)) (schedule rs) (mix (tm (value pre)) q) := by
  induction pre generalizing x q with
  | nil =>
    have t : tm (value [])=false := by rw [value,tm,dif_pos rfl]
    rw [wait,List.nil_append,Nat.sub_self,Nat.mul_zero,t]
    exact h
  | cons b pre ih =>
    rw [List.cons_append] at h
    have l : width rs.length≤width (pre++rs).length := by
      clear h ih
      rw [List.length_append]
      induction pre with
      | nil => simp
      | cons _ _ ih =>
        rw [List.length_cons,Nat.succ_add,width];omega
    have e : wait (b::pre) rs=total (pre++rs).length+wait pre rs := by
      rw [wait,List.cons_append,List.length_cons,←elapsed,wait]
      have p : width (pre++rs).length≤width ((pre++rs).length+1) := by rw [width];omega
      omega
    rw [e,run_add,addBit,commute b,assoc]
    exact ih (resume h)

theorem fork (h : At m x (schedule (b::bs)) q) :
    let j := address m bs.length
    let t := duration bs.length
    let e := cut m bs.length x
    let k := value bs
    let r := mix b q
    run x t j=b ∧ run x (t+24) (j+2)=r ∧
    run x (t+26) j=r ∧ run e 2 j=(!r) ∧
    Live m ⟨.scan,k,r.toNat⟩ (run x (t+26)) ∧
    Live m ⟨.scan,k,(!r).toNat⟩ (run e 2) ∧
    (0<k → Live m (begin 0 (sum k r)) (run x (total bs.length)) ∧
      Live m (begin 0 (sum k (!r))) (run e (jump bs.length))) := by
  have v := overwrite h
  have s := (reverse h).bit
  rw [restLength] at s
  refine ⟨v.1,v.2.2.1,v.2.2.2,s,entered (landed h),entered (reverse h),fun p =>
    ⟨restart (resume h) p,?_⟩⟩
  rw [jump,run_add];exact restart (bypass (reverse h)) p

theorem changed (h : At m x (schedule (b::bs)) q) (pre rs : Bits)
    (e : bs=pre++c::rs) :
    let t := wait pre (c::rs)+duration rs.length
    let j := address m rs.length
    let y := run x (total bs.length)
    let v := run (cut m bs.length x) (jump bs.length)
    run y t j=c ∧ run v t j=c ∧ run v t (j+18)=(!run y t (j+18)) ∧
      run v (t+26) j=(!run y (t+26) j) := by
  have a := resume h
  have f := bypass (reverse h)
  rw [←run_add] at f
  rw [e] at a f ⊢
  have u := overwrite (walk pre a)
  have g := overwrite (walk pre f)
  rw [complement] at g
  dsimp only [jump]
  rw [run_add _ (wait pre _),run_add _ (wait pre _),u.1,g.1,u.2.1,g.2.1,
    show wait pre (c::rs)+duration rs.length+26=wait pre (c::rs)+(duration rs.length+26) by omega,
    run_add _ (wait pre _),run_add _ (wait pre _),u.2.2.2,g.2.2.2,complement]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem history (h : At m x ds q) (v : At m (run x u) (schedule (b::bs)) r) :
    Window.History x (u+(duration bs.length+24)) (address m bs.length+2)
      (!flow ds q) (Wire.time m ds.length) := by
  have a := middle v
  rw [←run_add] at a
  obtain ⟨l,p⟩ := synchronized h a
  rw [List.length_cons] at l
  apply Window.splice h.report (by unfold Wire.time;omega)
    (by unfold address Wire.site Window.center;have := Window.pinLarge (Wire.horizon m);omega)
  have f := a.forcedReport
  have d (k : Bool) : flow (rest bs) k=mix (tm (value bs)) k := (pad bs).flow k |>.trans (carries _ _)
  rw [Wire.copy,d,complement] at f
  rw [show Wire.time m ds.length-(u+(duration bs.length+24))=
      2+13*(rest bs).length+Window.lag (Wire.horizon m) by unfold Wire.time;omega,
    ←p,flow,Wire.copy,d,run_add x u,←cut,aligned _ _ bs,←run_add]
  exact f

theorem intervention (pre rs : Bits) (b q : Bool) :
    let m := width (pre++b::rs).length
    let x := data (pre++b::rs) q
    let j := address m rs.length
    let t := wait pre (b::rs)+duration rs.length
    let r := mix (tm (value pre)) q
    run x t j=b ∧ run x t (j+18)=r ∧ run x (t+24) (j+2)=mix b r ∧
      run x (t+26) j=mix b r ∧
      Window.History x (t+24) (j+2) (!mix (tm (value (pre++b::rs))) q)
        (time (pre++b::rs).length) := by
  have h := supply (pre++b::rs) q
  have v := walk pre h
  have a := history h v
  rw [result,length] at a
  dsimp only
  rw [Nat.add_assoc _ _ 24,Nat.add_assoc _ _ 26]
  have d := overwrite v
  rw [run_add _ (wait pre _),run_add _ (wait pre _),run_add _ (wait pre _)]
  exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2,a⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
