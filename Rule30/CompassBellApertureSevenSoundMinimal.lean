import Rule30.CompassBellApertureSevenSoundMuting

/-! The same two-cell, all-tick detector simulates the whole
positive and negative Tide family, including the periods during
which the marked Queue head is read. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open SparseTag

variable (xs : Bits) (n : Nat) (b : Bool)

theorem positive : 0<(Extended.pair xs n).time := by
  rw [Extended.sameTime]
  exact Nat.mul_pos (by decide) (Tide.window xs n).1

def uniform : Simulation (@CTS.next SparseTag.program) SparseTag.target.marked Two.alarm where
  Rel s x := ∃xs n,(sim (Extended.pair xs n) (positive xs n)).Rel s x
  finish := by
    rintro s x ⟨xs,n,h⟩ g
    exact (sim (Extended.pair xs n) (positive xs n)).finish h g
  advance := by
    rintro s x ⟨xs,n,h⟩ g
    obtain ⟨u,l,v,w⟩ := (sim (Extended.pair xs n) (positive xs n)).advance h g
    exact ⟨u,l,⟨xs,n,v⟩,w⟩

theorem initialized :
    uniform.Rel (CTS.initial SparseTag.program (Tide.raw xs n b)) (Extended.code.row (Tide.raw xs n b)) := by
  rw [Extended.encoded]
  exact ⟨xs,n,(Extended.pair xs n).init b⟩

theorem verdict : Two.alarm.eventually (Extended.code.row (Tide.raw xs n b)) ↔ b=true :=
  (uniform.correct (initialized xs n b)).symm.trans (Tide.source xs n b)

theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (Tide.raw xs n b) ↔ Two.alarm.eventually (Extended.code.row (Tide.raw xs n b))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  apply Tide.nonregular xs d hd
  exact fun n l b => (h n l b).trans (verdict xs n b)

theorem ordinal (i : Nat) (h : b=true → i≤Tide.index xs.length n) :
    let q := Extended.pair xs n
    let w := Tide.raw xs n b
    let c := q.clock b
    let x := Extended.code.row w
    (c.RawReport (Fast.shape Extended.prog) 3 i 0 ↔ Mark (Flare.Focus.Path.state SparseTag.program w i)) ∧
    (c.RawReport (Fast.shape Extended.prog) 3 i 0 ↔
      ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧ Two.alarm.fires (run x t)) := by
  dsimp only
  rw [Extended.encoded]
  exact ⟨(Extended.pair xs n).reports b h,command (Extended.pair xs n) (positive xs n) h⟩

theorem yes :
    let q := Extended.pair xs n
    let c := q.clock true
    let k := Tide.index xs.length n
    let u := 128*Tide.time xs n
    let x := Extended.code.row (Tide.raw xs n true)
    x=c.x ∧ c.Loaded Extended.prog ∧ c.RawReport (Fast.shape Extended.prog) 3 k 0 ∧
    (∀i<k,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    c.Mark 14 3 (c.row q.age) ∧ ¬c.Mark 14 3 (Canal.Fork.viewed c (3*k+1) u 0) ∧
    ∀j<u,let t := Shell.date u j
         let y := view x j
         u<t ∧ t+98<q.start true (k+1) ∧ Break y t ∧
           Echo.Error y (t+13) ∧ Both y (t+98) ∧ QuietBoth (view (q.edit true) j) u := by
  let q := Extended.pair xs n
  have z := q.first
  have e : q.time=128*Tide.time xs n := Extended.sameTime xs n
  refine ⟨Extended.encoded xs n true,q.loaded true,z.1,z.2.1,z.2.2.2,?_,?_⟩
  · rw [←e];exact q.erased
  intro j h
  rw [←e] at h ⊢
  rw [Extended.encoded]
  obtain ⟨a,m,f,g,w⟩ := inside q j h
  rw [q.markedTime] at a
  exact ⟨a,m,f,g,w,(reversal q true j).2.2.2 rfl⟩

theorem no :
    let x := Extended.code.row (Tide.raw xs n false)
    let q := Extended.pair xs n
    (∀i,¬(q.clock false).RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    (∀i,∃j≥i,Tide.writes (q.tape false j)) ∧
    ∀j,Echo.steady (view x j) ∧ steady (view x j) ∧
      Two.alarm.eventually (view (q.edit false) j) := by
  have h := Extended.live xs n
  refine ⟨h.1,h.2.1,?_⟩
  intro j
  rw [Extended.encoded]
  have f := Shell.across ((Extended.pair xs n).entered false) j
  exact ⟨Echo.continued (Shell.start f) (Shell.silent f),silentInput f,
    (reversal (Extended.pair xs n) false j).1.mpr rfl⟩

/-- A one-cell every-tick color test anywhere in the western half
already fires in the first cycle of every unmarked preparation. -/
theorem unary {x : Row} {t m : Nat} (h : Shell.At x t m false)
    (i : Int) (l : i≤0) (v : Bool) : ∃j<13,run x j i=v := by
  let d := (-i).toNat
  have e : i=0-41*↑(d/41:Nat)-↑(d%41:Nat) := by unfold d;omega
  have z : ∀a : Fin 41,∀b : Bool,¬∀r : Fin 13,Canal.ground r.val a.val≠b :=
    by decide +kernel
  apply Classical.byContradiction
  intro g
  apply z ⟨d%41,by omega⟩ v
  intro r u
  apply g
  let j := (r.val+13-(d/41)%13)%13
  have q : Quiet x j := by
    intro k _ g
    by_cases c : k≤t
    · exact Shell.untouched h k (by omega) g
    rw [show k=t+(k-t) by omega,run_add] at g
    exact Canal.absent (Shell.off h) ⟨_,g⟩
  have a := farther (q.lower (Shell.start h)) (d/41)
  have f := a (d%41)
  rw [←e] at f
  refine ⟨j,by unfold j;omega,f.trans ?_⟩
  rw [Canal.ground,Canal.field,show (j+d/41)%13=r.val%13 by unfold j;omega]
  exact u

theorem immediate (i : Int) (l : i≤0) (v : Bool) :
    ∃j<13,run (Extended.code.row (Tide.raw xs n false)) j i=v := by
  rw [Extended.encoded]
  exact unary ((Extended.pair xs n).entered false) i l v

end Rule30.Watched.Control.Seven.Edge.Sound.Two
