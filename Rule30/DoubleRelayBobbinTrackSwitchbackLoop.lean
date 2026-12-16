import Rule30.DoubleRelayBobbinTrackSwitchbackStart
import Rule30.TrackChimeCycle

/-! Two modes on the identical clock and pin. One stores the first
bit forever, with no false starts on a low. The second one asks again
after every answer, restoring the very same western half each time. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
variable {l h : State} {x y : Row}

theorem stored (a : Open .quiet .ring x) (dense : Bool) (t : Nat) :
    mark dense x t ↔ x 224=true ∧ ∃n,t=43416*n+46099 := by
  let v := read (run x 30420)
  have p (n : Nat) : reg .quiet .ring (answer (x 224)) v n=answer (x 224) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [reg,ih]
      cases x 224 <;> simp only [answer,next,↓reduceIte,Bool.false_eq_true]
  have q (b : Bool) : answer b=.ring ↔ b=true := by decide +revert
  rw [reports a]
  constructor
  · rintro ⟨n,e,r⟩
    exact ⟨(q _).mp ((p n).symm.trans r),n,e⟩
  rintro ⟨f,n,e⟩
  exact ⟨n,e,(p n).trans ((q _).mpr f)⟩

theorem latched (east : Row) (b dense : Bool) (t : Nat) :
    mark dense (install .quiet .ring b east) t ↔ b=true ∧ ∃n,t=43416*n+46099 := by
  rw [stored (ready _ _ _ _),input]

theorem reuse (a : Open .ask .ask x) (n : Nat) :
    Open .ask .ask (run x (86832*n)) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    apply back ih
    unfold branch
    split <;> rfl

theorem same (a : Open .ask .ask x) (n : Nat) (j : Int) (l : j<224) :
    run x (86832*n) j=x j := shared (reuse a n) a l

theorem pulse (a : Open .ask .ask x) (dense : Bool) (t : Nat) :
    mark dense x t ↔ ∃n,t=86832*n+46099 ∧ run x (86832*n) 224=true := by
  constructor
  · intro g
    have q : mark dense (run x (86832*(t/86832))) (t%86832) := by
      rw [mark,←Beacon.Long.shift,Nat.div_add_mod];exact g
    obtain ⟨b,t'⟩ := (one (reuse a _) dense (by omega)).mp q
    exact ⟨_,by omega,b⟩
  rintro ⟨n,rfl,g⟩
  rw [mark,Beacon.Long.shift]
  exact (one (reuse a n) dense (by decide : 46099<89515)).mpr ⟨g,rfl⟩

theorem reset (a : Open .ask .ask x) (n : Nat)
    (m : ∀j<224,y j=run x (86832*n) j) :
    Open .ask .ask y ∧
    (∀dense t,mark dense y t ↔ ∃k,t=86832*k+46099 ∧ run y (86832*k) 224=true) ∧
    (∀j<224,run y 86832 j=x j) := by
  have b := replace (reuse a n) m
  exact ⟨b,pulse b,fun j l=>(same b 1 j l).trans (shared b a l)⟩

def flip (x : Row) : Row := fun j=>if j=224 then !x j else x j

theorem causal (a : Open .ask .ask x) (n : Nat) (dense : Bool) :
    let y := run x (86832*n)
    (∀j : Int,j≠224 → flip y j=y j) ∧
      (mark dense (flip y) 46099 ↔ ¬mark dense y 46099) ∧
      ∀k,Open .ask .ask (run (flip y) (86832*k)) := by
  intro y
  have b : Open .ask .ask y := reuse a n
  have c : Open .ask .ask (flip y) :=
    replace b (fun j l=>if_neg (by omega))
  refine ⟨fun _ l=>if_neg l,?_,reuse c⟩
  rw [one c dense (by decide : 46099<89515),one b dense (by decide : 46099<89515),
    flip,if_pos rfl]
  cases y 224 <;> decide

end Rule30.TrackChime.Switchback
