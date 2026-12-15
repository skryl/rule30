import Rule30.CompassBellApertureSevenSoundMarkRead

/-! A family of distinct positive launch dates at one physical
reference phase, interval width, geometry, tap and read time.
All negative companions share those same choices. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open SparseTag

variable (xs : Bits) (n : Nat)

theorem launchTime :
    markedAt xs n+ref.P*Tide.entry xs n true=horizon xs.length n := by
  rw [markedAt,Envelope.Pair.time,Extended.age,horizon]
  change ref.P*Tide.age xs n+_=_
  rw [←Nat.mul_add,Nat.add_comm (Tide.age ..),Tide.arrival]

theorem uniqueDate {ys : Bits} (l : xs.length=ys.length)
    (e : markedAt xs n=markedAt ys n) : xs=ys := by
  rw [markedAt,markedAt,Extended.sameTime,Extended.sameTime] at e
  exact (Tide.distinct xs n (by rw [l]) (Nat.eq_of_mul_eq_mul_left (by decide : 0<128) e)).1

theorem traces :
    let q := Extended.pair xs n
    let c := clock xs n true
    let k := Tide.index xs.length n
    let u := markedAt xs n
    let t := horizon xs.length n
    let F := Shell.date t 0
    let x := code.row (Tide.raw xs n true)
    x=c.x ∧ c.Loaded Extended.prog ∧ c.RawReport (Fast.shape Extended.prog) 3 k 0 ∧
    (∀i<k,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    c.Mark 14 3 (c.row (Tide.age xs n)) ∧ q.start true k=u ∧
    u<t ∧ t<F ∧ F+98<q.start true (k+1) ∧
    run x t (port xs.length n)=true ∧ Break x F ∧ Two.Both x (F+98) ∧
    ¬c.Mark 14 3 (Canal.Fork.viewed c (count xs.length n) u 0) ∧
    run (changedAt xs n u) (t-u) (port xs.length n)=false ∧
    Two.QuietBoth (changedAt xs n t) t := by
  obtain ⟨a,e,_,g⟩ := occupied xs n
  have h := entered xs n true
  have r := (time xs n).1
  have z := inside xs n 0 (Nat.zero_le _)
  refine ⟨(encoded xs n true).trans (liveRow xs n true).symm,loaded xs n true,a,e,g,
    (Extended.pair xs n).markedTime,r,z.2.1,z.2.2,?_,?_,?_,(removed xs n).1,
    (one xs n _ (Nat.le_of_lt r)).2.1,?_⟩
  · rw [encoded];exact h.2
  · rw [encoded];exact Shell.broken h
  · rw [encoded];exact Two.direct h
  rw [←(diagnostics xs n 0).2.2.2.2.1]
  exact Two.muted (other h)

theorem ongoing :
    let c := clock xs n false
    let x := code.row (Tide.raw xs n false)
    let q := Extended.pair xs n
    x=c.x ∧ c.Loaded Extended.prog ∧ (∀i,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    (∀i,∃j≥i,Tide.writes (q.tape false j)) ∧
    ¬Two.alarm.eventually x ∧ Two.steady x ∧
    Two.alarm.eventually (compensated xs n false) := by
  have h := entered xs n false
  refine ⟨(encoded xs n false).trans (liveRow xs n false).symm,loaded xs n false,
    fun i g => (Tide.sustained xs n i).2
      ((reports xs n false (i:=i) (fun e => by contradiction)).mp g),Tide.recurring xs n,
    ?_,?_,(Two.output (other h)).1.mpr rfl⟩
  · rw [encoded,(Two.output h).1];decide
  rw [encoded];exact Two.silentInput h

theorem family (m : Nat) :
    let p := width n m
    let t := horizon p n
    let F := Shell.date t 0
    let k := Tide.index p n
    ∃r<slots n,∃f : Fin (2^m) → Bits,
      (∀i,(f i).length=p ∧ dial (f i) n=r) ∧
      (∀i b,let w := Tide.raw (f i) n b
            let x := code.row w
            w.length=Tide.size p n ∧ (code.data w).length=length p n ∧
            x=(placement p n r (Tide.entry (f i) n b)).physical ∧
            (clock (f i) n b).tap (count p n)=ray p n ∧
            run x t (port p n)=b ∧ (Two.alarm.eventually x ↔ b=true)) ∧
      (∀i,let x := code.row (Tide.raw (f i) n true)
          let q := Extended.pair (f i) n
          q.start true k=markedAt (f i) n ∧ q.start true k<t ∧ t<F ∧
            F+98<q.start true (k+1) ∧ Two.Both x (F+98)) ∧
      (∀i j,markedAt (f i) n=markedAt (f j) n → i=j) ∧
      ∀i j b c u,run (code.row (Tide.raw (f i) n b)) u=
        run (code.row (Tide.raw (f j) n c)) u → i=j ∧ b=c := by
  obtain ⟨r,h,f,z,g⟩ := distinct n m
  refine ⟨r,h,f,z,?_,?_,?_,?_⟩
  · intro i b
    have e := (z i).1
    dsimp only
    rw [←e,Tide.length,footprint,(correct _ _ _).trans (Tide.source _ _ _),encoded,position]
    have w := (contact (f i) n b).2
    exact ⟨rfl,rfl,by rw [physical,input,(z i).2],rfl,w,Iff.rfl⟩
  · intro i
    dsimp only
    rw [←(z i).1,encoded]
    have a := inside (f i) n 0 (Nat.zero_le _)
    exact ⟨(Extended.pair (f i) n).markedTime,a.1,a.2.1,a.2.2,Two.direct (entered ..)⟩
  · exact fun i j e => g i j (uniqueDate _ n ((z i).1.trans (z j).1.symm) e)
  intro i j b c u e
  have a := recognize ((z i).1.trans (z j).1.symm) e
  exact ⟨g _ _ a.1,a.2⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Later
