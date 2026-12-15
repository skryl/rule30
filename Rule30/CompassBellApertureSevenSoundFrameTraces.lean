import Rule30.CompassBellApertureSevenSoundFrameUnique

/-! The exposed bit sits on the raw moving Queue ray.
Flipping just this bit when the first generated mark launches
removes the parse and preserves every receiver phase forever. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open SparseTag Tower.Sentry

variable (xs : Bits) (n : Nat)

theorem receiver (j : Nat) :
    let x := view (physical xs n true) j
    let y := view (edited xs n true) j
    let u := opening xs n
    let F := first xs n+1677*j
    Break x F ∧ Two.Both x (F+98) ∧
      Landing.InPhase y u ∧ Two.QuietBoth y u ∧ ¬alarmBit.eventually y := by
  have h := Shell.across (entered xs n true) j
  rw [show first xs n+1677*j=Shell.date (opening xs n) (40*stages xs+j) by
    unfold first Shell.date;omega]
  exact ⟨Shell.broken h,Two.direct h,sustained xs n j,
    (reversalBoth xs n true j).2.2.2 rfl,absent xs n j⟩

private theorem origin (x : Row) : view x 0=x := by
  funext i
  simp [view]

theorem traces :
    let q := Extended.pair xs n
    let c := clock xs n true
    let k := Tide.index xs.length n
    let u := opening xs n
    let j := Later.count xs.length n
    let F := first xs n
    let x := code.row (Tide.raw xs n true)
    let y := Canal.Fork.cut c j u
    x=c.x ∧ c.Loaded Extended.prog ∧ c.RawReport (Fast.shape Extended.prog) 3 k 0 ∧
    (∀i<k,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    c.Mark 14 3 (c.row (Tide.age xs n)) ∧ 6929*q.start true k=u ∧
    u<F ∧ F+98<6929*q.start true (k+1) ∧
    c.tap j+↑u=position xs n ∧ run x u (position xs n)=true ∧
    Break x F ∧ Two.Both x (F+98) ∧
    (∀i,y i≠run x u i ↔ i=position xs n) ∧
    ¬c.Mark 14 3 (Canal.Fork.viewed c j u 0) ∧
    Landing.InPhase y u ∧ Two.QuietBoth y u ∧ ¬alarmBit.eventually y := by
  obtain ⟨a,e,_,g⟩ := occupied xs n
  have z := inside xs n 0 (Nat.zero_le _)
  have v := receiver xs n 0
  dsimp only at z v
  rw [Nat.mul_zero,Nat.add_zero] at z
  rw [Nat.mul_zero,Nat.add_zero,origin,origin] at v
  rw [encoded]
  exact ⟨(liveRow xs n true).symm,loaded xs n true,a,e,g,z.1,z.2.1,z.2.2,
    (signal xs n true).1,(signal xs n true).2,v.1,v.2.1,single xs n true,
    erased xs n,v.2.2⟩

theorem ongoing :
    let c := clock xs n false
    let x := code.row (Tide.raw xs n false)
    let q := Extended.pair xs n
    let u := opening xs n
    x=c.x ∧ c.Loaded Extended.prog ∧ (∀i,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    (∀i,∃j≥i,Tide.writes (q.tape false j)) ∧
    run x u (position xs n)=false ∧ Rings x ∧
    ¬Two.alarm.eventually x ∧ Two.steady x ∧
    Two.alarm.eventually (edited xs n false) := by
  have h := entered xs n false
  have v := (reversalBoth xs n false 0).1.mpr rfl
  rw [origin] at v
  rw [encoded]
  exact ⟨(liveRow xs n false).symm,loaded xs n false,
    fun i g => (Tide.sustained xs n i).2
      ((reports xs n false (i:=i) (fun e => by contradiction)).mp g),Tide.recurring xs n,
    h.2,Shell.silent h,fun l => Bool.false_ne_true ((Two.output h).1.mp l),Two.silentInput h,v⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
