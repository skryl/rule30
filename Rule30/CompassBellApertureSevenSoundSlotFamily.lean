import Rule30.CompassBellApertureSevenSoundSlotMemory

/-! One period per size. For each positive input there are
m+1 distinct negative inputs with the same contact date. An
arbitrary m-bit word can be used as the first m data symbols. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open SparseTag (Bits)

private theorem recoverSlots {x y : Bits} (h : slots x=slots y) : x=y := by
  have g := congrArg List.length h
  rw [width,width] at g
  induction x generalizing y with
  | nil => cases y <;> simp_all <;> omega
  | cons b x ih =>
    cases y with
    | nil => simp at g;omega
    | cons c y =>
      change unit b++slots x=unit c++slots y at h
      have w : (unit b).length=(unit c).length := by cases b <;> cases c <;> rfl
      have u := List.append_inj_left h w
      have e : b=c := by cases b <;> cases c <;> revert u <;> decide +kernel
      simp only [List.length_cons] at g
      rw [e,ih (List.append_inj_right h w) (by omega)]

def wings (n : Nat) (w : Bits) (h : w.length=n+1) : Data where
  n := n
  left := w
  right := negate w
  lw := h
  rw := by simp [negate,h]
  active := (both w).trans h

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m)

theorem recover (d : Data) (u : a.n=d.n) (g : a.filled=d.filled) : a.left=d.left := by
  apply recoverSlots
  simp only [filled,stem,List.append_assoc] at g
  exact List.append_inj_left g (by rw [width,width,a.lw,d.lw,u])

include l

theorem family (b : Bool) :
    let v := a.raw p b
    let c := clock v
    let x := code.row v
    let u := period a.n*(rank a.n-entry a.filled)
    v.length=a.size ∧ (code.data v).length=widthAt a.n ∧
      c.x=x ∧ c.P=period a.n ∧ c.E=entry v ∧ c.Loaded Extended.prog ∧
      c.tap (site a.n)=origin a.n ∧
      (∀t,∀i≥origin a.n,Ruler.frame x t i=
        Ruler.frame ((master a.n).row (entry v)) t (i+displacement a.n)) ∧
      time v=u ∧ run x u (origin a.n+↑u)=b ∧
      (Two.alarm.eventually x ↔ b=true) := by
  let v := a.raw p b
  have e : level v=a.n := a.readLevel p b l
  have w := a.fixed p l b
  have t := position v
  have r := (a.signal p l b).2
  change (clock v).tap (site (level v))=origin a.n at w
  rw [w] at t
  change run (code.row v) (time v) (pin v)=b at r
  rw [←t] at r
  rw [e] at w
  have h := rate v
  rw [e] at h
  dsimp only
  rw [←(a.common p l b).1]
  exact ⟨a.full p b l,a.footprint p l b,(seed _).2.trans (encoded _).symm,h,(seed _).1,
    loaded _,w,by rw [encoded];exact a.above p l b,rfl,r,(a.correct p l b).2⟩

theorem positiveRun :
    let v := a.raw p true
    let x := code.row v
    let c := clock v
    let j := site a.n
    let u := time v
    let y := edited v
    let K := index a.n
    (∀i<K,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
    c.RawReport (Fast.shape Extended.prog) 3 K 0 ∧ start v K=u ∧
    c.Mark 14 3 (c.row (age v)) ∧ c.tap j+↑u=pin v ∧ run x u (pin v)=true ∧
    (∀i,y i≠run x u i ↔ i=pin v) ∧
    ¬c.Mark 14 3 (Canal.Fork.viewed c j u 0) ∧
    ∀m,let F := first v+1677*m
       Break (view x m) F ∧ Two.Both (view x m) (F+98) ∧
       (4*m≤u → u<F ∧ F+98<start v (K+1)) ∧
       Landing.InPhase (view y m) u ∧ Two.QuietBoth (view y m) u ∧
       ¬alarmBit.eventually (view y m) := by
  have h := a.firstReport p l
  have z := position (a.raw p true)
  rw [a.readLevel p true l] at z
  refine ⟨h.1,h.2.1,a.atEnd p l,h.2.2.2.2,z,(a.signal p l true).2,single _,a.erased p l,?_⟩
  rw [encoded]
  exact fun m => ⟨(a.receiver p l m).1,(a.receiver p l m).2,a.inside p l m,a.preserved p l m⟩

theorem negativeRun :
    let v := a.raw p false
    let x := code.row v
    let c := clock v
    (∀i,¬c.RawReport (Fast.shape Extended.prog) 3 i 0) ∧
      (∀j r w,c.parse (c.row (age v)) j (r::w)=false) ∧
      run x (time v) (pin v)=false ∧
      ∀j,Rings (view x j) ∧ Two.steady (view x j) ∧
        ¬Two.alarm.eventually (view x j) ∧ Two.alarm.eventually (view (edited v) j) := by
  refine ⟨fun i h => (a.sustained p l i).2
    ((a.reports p l false (i:=i) (by simp [Envelope.Pair.Live])).mp h),
    a.noParse p l,(a.signal p l false).2,?_⟩
  rw [encoded]
  intro j
  have e := Shell.across (a.entered p l false) j
  exact ⟨Shell.silent e,Two.silentInput e,fun h => Bool.false_ne_true ((Two.output e).1.mp h),
    (a.reversal p l false j).1.mpr rfl⟩

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
