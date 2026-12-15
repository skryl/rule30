import Rule30.WatchHeadCanalOffsetFinite

/-! All physical time shifts are recoverable. The actual Queue
parses every intermediate generation on the translated orbit. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Column.Heartbeat (pulse lost breaks)
open Pivot (domain)
open Depth (rounds)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits) (a : xs.length=armSize n)
include a

theorem inject (ys : Bits) (b : ys.length=armSize n) :
    (contact n xs=contact n ys ↔ xs=ys) ∧ (stamp n xs=stamp n ys ↔ xs=ys) := by
  have d : stamp n xs=stamp n ys ↔ xs=ys := by
    constructor
    · intro e
      rw [←readDate n xs a,e,readDate n ys b]
    exact fun h => congrArg _ h
  refine ⟨⟨fun e => d.mp ?_,fun h => congrArg _ h⟩,d⟩
  have p := date n xs a
  have q := date n ys b
  rw [stamp,stamp,show elapsed n xs=elapsed n ys by omega]

theorem common (ys : Bits) (b : ys.length=armSize n) (j : Nat) :
    run (physical n xs w) (contact n xs+j)=run (physical n ys w) (contact n ys+j) := by
  rw [meet n xs w a,meet n ys w b]

theorem ageEq :
    ageAt n xs=Focus.Path.elapsed program (put n xs (intact n)) (index n) := by
  have p : domain n (intact n) := .inl (.inl rfl)
  rw [Focus.Path.elapsed,laterSame n xs _ a p _ (by simp only [index];omega),generated,
    launchAt n xs _ a p,ageAt,←Nat.sub_sub]
  rfl

theorem generatedAt (j : Nat) (l : j≤rounds (baseIndex n)) :
    let q := clock n xs (intact n)
    ∃k,armSize n=2^j*(k+1) ∧
      let i := atRound n k j
      let u := Focus.Path.elapsed program (put n xs (intact n)) i
      i<index n ∧ u<ageAt n xs ∧ q.State (phaseState k) u ∧
      q.parse (q.row u) (3*i) (phaseState k).tape=true := by
  have p : domain n (intact n) := .inl (.inl rfl)
  obtain ⟨k,_,e,_,c,v⟩ := descent n j l
  have g : atRound n k j<index n := by
    have h := (Depth.factor k).1
    simp only [atRound,index,Ratio.delay]
    omega
  have f := advancing n xs _ a p _ (fun _ => Nat.le_of_lt g)
  dsimp only at f ⊢
  have u : state program (intact n) (atRound n k j)=phaseState k := v.1
  rw [laterSame n xs _ a p _ (by unfold atRound;omega),u] at f
  rw [expand] at e
  refine ⟨_,e,g,?_,f.1,f.2.1⟩
  rw [ageEq n xs a]
  exact Focus.Path.earlier (loaded n xs _) (initialRank n xs _ a p)
    (paths n xs _ a p _ (fun _ => Nat.le_refl _)).live g

variable (p : domain n w)
include p

theorem parsed :
    let q := clock n xs w
    q.Mark program.size 3 (q.row (ageAt n xs)) ↔ w=intact n := by
  refine Iff.trans ?_ (Pivot.parsed n w p)
  constructor
  · rintro ⟨j,v,h,g⟩
    exact ⟨j,v,h,(parsedAt n xs w a p j _).symm.trans g⟩
  rintro ⟨j,v,h,g⟩
  exact ⟨j,v,h,(parsedAt n xs w a p j _).trans g⟩

theorem continuing (e : w≠intact n) :
    let q := clock n xs w
    (∀k,¬q.RawReport (shape program) 3 k 0) ∧
    (∀k,∃j≥k,Tide.writes (state program (put n xs w) j)) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x := by
  refine ⟨fun k l => e ((Pivot.source n p).mp ⟨k,(reports n xs w a p k).mp l⟩),?_,?_⟩
  · intro k
    obtain ⟨j,l,h⟩ := Pivot.recurring n w p e (k+size n)
    refine ⟨j,by omega,?_⟩
    rw [laterSame n xs w a p j (by omega)]
    exact h
  rw [actual]
  exact ⟨(forever n xs w a p e).2.1,fun f => e ((spatial n xs w a p).mp f)⟩

theorem works :
    let x := code.row (put n xs w)
    let q := clock n xs w
    x=q.x ∧ q.Loaded program ∧ q.P=2^28 ∧
    q.tap (address n+1)+↑(contact n xs)=Pivot.point n ∧
    ((∃i,lost x i) ↔ Reaches (CTS.initial program (put n xs w))) ∧
    ((∃i,lost x i) ↔ ∃i,q.RawReport (shape program) 3 i 0) ∧
    ((∃i,lost x i) ↔ q.Mark program.size 3 (q.row (ageAt n xs))) ∧
    (∀t,breaks x t ↔ w=intact n ∧ t=stamp n xs) ∧
    ∀t,breaks x t → decode n t=xs := by
  have u := response n xs w a p
  have e := (installed n xs w a p).trans (actual n xs w).symm
  refine ⟨e,loaded ..,rate ..,location n xs w a,u.1,?_,?_,u.2.2⟩
  · rw [u.2.1,e]
    exact observer n xs w a p
  rw [installed n xs w a p,loss n xs w a p]
  exact (parsed n xs w a p).symm

end Rule30.SparseTag.Square.Offset
