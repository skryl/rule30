import Rule30.BobbinLogicTailPrimeEpochSwitchRoute

/-!
An actual change, followed by a data-dependent update. Fix an
arbitrary previous history, then require the next operation to flip.
Its output physically selects a hold or a flip on the next target.
The polarity of the choice is common to both outputs, all old targets
and every finite higher word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def Drive (s : Tape) (R : Nat → Nat) (i : Nat) (u : Nat → Bool)
    (phase sign bit old : Bool) (m : Nat) (v : Nat → Bool) (t : Nat) :=
  let a := atGate s t i
  let b := atGate s t (i+1)
  let c := atGate s t (i+2)
  Chain.Past (bank s R) i t u ∧
  a (R i)=phase ∧ a (R (i+1))=(!bit) ∧
  b (R (i+1))=bit ∧ b (R (i+2))=old ∧
  c (R (i+2))=(old ^^ (bit ^^ sign)) ∧
  ∀j<m,b (R (i+3+j))=v j

variable {s : Tape} {d : Nat} {R : Nat → Nat}

theorem Tower.drive (h : Tower s d R) (i : Nat) (u : Nat → Bool) :
    ∃phase sign : Bool,∀bit old m v,∃p<2^(i+1+(2+m)),∀t,
      Drive s R i u phase sign bit old m v t ↔ t%2^(i+1+(2+m))=p := by
  let before := fun j => if j=i then true else u j
  obtain ⟨g,a,_⟩ := h.live i u
  obtain ⟨q,b,f⟩ := h.live (i+1) before
  refine ⟨!g.a,q.a,fun bit old m v => ?_⟩
  let w := fun j => if j=0 then bit else if j=1 then old else v (j-2)
  obtain ⟨p,l,e⟩ := f (2+m) w
  refine ⟨p,l,fun t => ?_⟩
  rw [←e]
  constructor
  · rintro ⟨past,_,x,y,z,_,more⟩
    constructor
    · intro j k
      by_cases h : j=i
      · subst j
        change (atGate s t i (R (i+1)) ^^ atGate s t (i+1) (R (i+1)))=before i
        rw [x,y]
        simp [before]
      rw [past _ (by omega)]
      simp [before,h]
    intro j k
    match j with
    | 0 => exact y
    | 1 => exact z
    | j+2 =>
      have m := more j (by omega)
      rw [Chain.view,bank,show i+1+(j+2)=i+3+j by omega]
      simpa only [w,if_neg (show j+2≠0 by omega),if_neg (show j+2≠1 by omega),
        Nat.add_sub_cancel] using m
  rintro ⟨past,z⟩
  have prior : Chain.Past (bank s R) i t u := by
    intro j k
    have e := past j (by omega)
    simpa [before,Nat.ne_of_lt k] using e
  have tgl : Chain.changed (bank s R) i t=true := by
    simpa only [before,if_pos rfl] using past i (by omega)
  have l : atGate s t (i+1) (R (i+1))=bit := z 0 (by omega)
  have r : atGate s t (i+1) (R (i+2))=old := z 1 (by omega)
  have first : atGate s t i (R i)=(!g.a) := by
    have x := (a t prior).1
    rw [tgl] at x
    exact (show ∀v g : Bool,true=(v ^^ g) → v=(!g) by decide) _ _ x
  have flip : atGate s t i (R (i+1))=(!bit) := by
    change (atGate s t i (R (i+1)) ^^ atGate s t (i+1) (R (i+1)))=true at tgl
    rw [l] at tgl
    exact (show ∀v b : Bool,(v ^^ b)=true → v=(!b) by decide) _ _ tgl
  refine ⟨prior,first,flip,l,r,?_,fun j y => ?_⟩
  · have step := (b t past).2.1
    rw [←l,←r]
    exact step
  have x := z (j+2) (by omega)
  rw [Chain.view,bank,show i+1+(j+2)=i+3+j by omega] at x
  simpa only [w,if_neg (show j+2≠0 by omega),if_neg (show j+2≠1 by omega),
    Nat.add_sub_cancel] using x

theorem driven :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i u,∃phase sign : Bool,∀bit old m v,∃p<2^(i+1+(2+m)),∀t,
        Drive (input false empty) R i u phase sign bit old m v t ↔
          t%2^(i+1+(2+m))=p := by
  obtain ⟨d,R,g,h,c⟩ := connected
  exact ⟨d,R,g,h,c,h.drive⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
