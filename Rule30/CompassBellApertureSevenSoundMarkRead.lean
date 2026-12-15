import Rule30.CompassBellApertureSevenSoundCompensation

/-! The raw marked launch and the later common read are on
the same moving tap. The launch can be moved without changing
the width, read site, receiver, or common read time. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open Flare
open Tower.Sentry
open SparseTag

def markedAt (xs : Bits) (n : Nat) := (Extended.pair xs n).time
def changedAt (xs : Bits) (n : Nat) (u : Nat) :=
  Canal.Fork.cut (clock xs n true) (count xs.length n) u
def compensated (xs : Bits) (n : Nat) (b : Bool) :=
  alternate (physical xs n b) (horizon xs.length n)

variable (xs : Bits) (n : Nat)

theorem strobe : markedAt xs n=(clock xs n true).P*Tide.age xs n := by
  rw [markedAt,Envelope.Pair.time,Extended.age];rfl

theorem occupied :
    let c := clock xs n true
    let i := Tide.index xs.length n
    let a := Tide.age xs n
    c.RawReport (Fast.shape Extended.prog) 3 i 0 ∧
    (∀k<i,¬c.RawReport (Fast.shape Extended.prog) 3 k 0) ∧
    Canal.Age.Run Extended.prog c 0 i a ∧ c.Mark 14 3 (c.row a) := by
  let q := Extended.pair xs n
  let c := clock xs n true
  have r := (reports xs n true (i:=q.index) (fun _ => Nat.le_refl _)).mpr q.marked
  refine ⟨r,fun j h e => (q.before j h).2 ((reports xs n true (i:=j)
    (fun _ => Nat.le_of_lt h)).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Canal.Age.raw (loaded xs n true) r
  have a := g.edge (w:=q.raw true) rfl
  change Rotor.Front.Pair.Compass.Queue.launch 0 (q.raw true)+u=
    Rotor.Front.Pair.Compass.Queue.launch (3*q.index) (q.stateAt true q.index).tape at a
  rw [q.copyAt true (fun _ => Nat.le_refl _)] at a
  have h : u=q.age := Nat.add_left_cancel (a.trans q.arrival.symm)
  rw [Extended.age] at h
  rw [←h]
  exact ⟨g,z⟩

private theorem record (m : Shell.Feed) : m.clock.x=m.physical ∧ m.clock.E=m.entry := ⟨rfl,rfl⟩

theorem liveRow (b : Bool) : (clock xs n b).x=physical xs n b :=
  (record (input xs n b)).1

private theorem stamp :
    let c := clock xs n true
    ∃w,c.E+Tide.age xs n=Rotor.Front.Pair.Compass.Queue.launch (Tide.address xs.length n) (true::w) := by
  have e : (clock xs n true).E=Tide.entry xs n true := (record (input xs n true)).2
  dsimp only
  rw [e,Tide.arrival,Tide.rank,Ratio.payload]
  exact ⟨_,rfl⟩

private theorem coord (p n : Nat) : ray p n=line (horizon p n) := rfl

theorem removed :
    let c := clock xs n true
    let u := markedAt xs n
    let k := count xs.length n
    ¬c.Mark 14 3 (Canal.Fork.viewed c k u 0) ∧
    ¬c.Mark 14 3 (Ruler.frame (compensated xs n true) u) := by
  obtain ⟨_,g⟩ := stamp xs n
  have e := strobe xs n
  refine ⟨Canal.Fork.noMark g
    (Canal.Fork.contrast (t:=markedAt xs n) (d:=0) (by omega)) 14 3,?_⟩
  apply Canal.Fork.noMark g
  rw [Fast.Clock.row,liveRow,←e]
  change Rightmost _ _ ((clock xs n true).tap (count xs.length n))
  rw [position,coord]
  have h := changed (physical xs n true) (horizon xs.length n) (markedAt xs n)
  unfold compensated
  exact ⟨h.1,fun i l => h.2 (i+(markedAt xs n:Int)) (by omega)⟩

theorem one (u : Nat) (l : u≤horizon xs.length n) :
    let x := physical xs n true
    let t := horizon xs.length n
    let r := port xs.length n
    let y := changedAt xs n u
    run x t r=true ∧ run y (t-u) r=false ∧
      ∀i>r,run y (t-u) i=run x t i := by
  have a := (contact xs n true).2
  have e : changedAt xs n u=Tower.Sentry.flip (run (physical xs n true) u)
      (line (horizon xs.length n)+↑u) := by
    rw [changedAt,Canal.Fork.cut,position,coord,liveRow]
  have g (i : Int) (z : port xs.length n≤i) := relay (physical xs n true) l i z
  simp only [←run_add,Nat.add_sub_of_le l,final,show Shell.base (horizon xs.length n) 0+33=port xs.length n from rfl] at g
  rw [e]
  refine ⟨a,?_,?_⟩
  · rw [g _ (Int.le_refl _),Tower.Sentry.flip,Tower.trial,if_pos rfl,a];rfl
  intro i z
  rw [g i (Int.le_of_lt z),Tower.Sentry.flip,Tower.trial,
    if_neg (Int.ne_of_gt z)]

theorem diagnostics (j : Nat) :
    let t := horizon xs.length n
    let u := markedAt xs n
    let v := port xs.length n
    let x := physical xs n true
    let y := compensated xs n true
    u<t ∧ run (changedAt xs n u) (t-u) v=false ∧
    Rightmost (run y u) (run x u) (ray xs.length n+↑u) ∧
    (∀i,run y u i≠run x u i →
      ray xs.length n+↑u-(40*↑(t-u:Nat)+115)<i ∧ i≤ray xs.length n+↑u) ∧
    run y t=changedAt xs n t ∧
    Two.Both (view x j) (Shell.date t j+98) ∧
    Two.steady (view y j) ∧ Echo.steady (view y j) ∧ Rings (view y j) := by
  have u := (time xs n).1
  have h := entered xs n true
  have a := Shell.across h j
  have b := Shell.across (other h) j
  rw [Nat.zero_add] at a b
  refine ⟨u,(one xs n _ (Nat.le_of_lt u)).2.1,changed _ _ _,span h (Nat.le_of_lt u),?_,
    Two.direct a,Two.silentInput b,Echo.continued (Shell.start b) (Shell.silent b),Shell.silent b⟩
  dsimp only [compensated,changedAt]
  rw [final,Canal.Fork.cut,(contact xs n true).1,liveRow,port]

end Rule30.Watched.Control.Seven.Edge.Sound.Later
