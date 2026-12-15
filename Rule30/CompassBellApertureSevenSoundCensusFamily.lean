import Rule30.CompassBellApertureSevenSoundCensusLanguage
import Rule30.CompassBellApertureSevenSoundCensusWire

/-! One loaded cyclic tag system and a literal filter. The command
horizon, ray, strobe rate and width depend only on length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open SparseTag (Bits)
open Transfer (ones)

theorem all (w : Bits) :
    (Two.alarm.eventually (code.row w) ↔ Power (ones w+2)) ∧
    (alarmBit.eventually (code.row w) ↔ Power (ones w+2)) ∧
    (Failed (code.row w) ↔ Power (ones w+2)) := by
  have g (v : Bits) (b : Bool) :
      Failed (code.row (b::v)) ↔ Power (number v b) := by
    rw [encoded]
    exact (Shell.verdict (entered v b)).2.trans (calibrated v b)
  cases w with
  | nil =>
    have e : code.row []=code.row [false] := by
      rw [code,Shell.encoded,Shell.encoded];rfl
    rw [e]
    exact ⟨(verdict [] false).1,(verdict [] false).2,g [] false⟩
  | cons b v => exact ⟨(verdict v b).1,(verdict v b).2,g v b⟩

variable (v : Bits) (b : Bool)

theorem family :
    let n := v.length
    let c := clock v b
    let x := directCode.row (raw v b)
    let k := index n
    k=24*n+61 ∧ (raw v b).length=length n ∧ (directCode.data (raw v b)).length=span n ∧
      c.Loaded program ∧ c.x=x ∧ c.P=period n ∧ c.E=entry v b ∧
      ForwardLoom.Spark.tap c k=origin n ∧
      (∀i<k,run x (start v b i) (point v b i)=false) ∧
      (run x (time v) (origin n+↑(time v))=true ↔ b=parity v) ∧
      (Two.alarm.eventually x ↔ Halts CTS.next CTS.halted (CTS.initial program (raw v b))) ∧
      (alarmBit.eventually x ↔ Power (number v b)) ∧
      (alarmBit.eventually x ↔
        c.parse (c.row (wait v)) (3*k) []=true ∧ (∃i,Live v b i ∧ start v b i=time v)) := by
  have g : (directCode.data (raw v b)).length=span v.length := by
    rw [directCode,Shell.width,extracted]
    have h := footprint v b
    rwa [code,Shell.width] at h
  dsimp only
  rw [literalCode,geometry]
  exact ⟨by unfold index length;omega,full v b,g,loaded v b,
    (seed v b).2.trans (encoded v b).symm,speed v b,(seed v b).1,
    fixed v b,fun _ h => prior v b h,by rw [Census.read,Census.select],
    (sound v b).1,(verdict v b).2,contactIff v b⟩

theorem positiveRun (h : Power (number v b)) :
    let c := clock v b
    let x := code.row (b::v)
    let k := index v.length
    let t := time v
    let F := firstLoss v
    (∀i<k,¬CTS.halted (source v b i)) ∧ CTS.halted (source v b k) ∧
    c.parse (c.row (wait v)) (3*k) []=true ∧ start v b k=t ∧ point v b k=pin v ∧
    run x t (pin v)=true ∧ t<release v ∧ release v<F ∧
    Break x F ∧ Two.Both x (F+98) ∧
    (∀i,edited v b i≠run x t i ↔ i=pin v) ∧
    (∀j,c.parse (Canal.Fork.viewed c (site v.length) t 0) j []=false) ∧
    Landing.InPhase (edited v b) t ∧
    ¬alarmBit.eventually (edited v b) ∧ ¬Two.alarm.eventually (edited v b) := by
  obtain ⟨a,d,g,t,p,r⟩ := genuine v b h
  obtain ⟨l,u,z⟩ := direct v b h
  exact ⟨a,d,g,t,p,r,(delayed v).2.1,l,u,z,single v b,erased v b h,prevents v b h⟩

theorem negativeRun (h : ¬Power (number v b)) :
    let x := code.row (b::v)
    (∀i,¬CTS.halted (source v b i)) ∧
    (∀i,start v b i≠time v) ∧
    (∃j p n,p%4=1 ∧ j+4*(n+1)=index v.length ∧
      source v b j=cfg p (group (n+1)) ∧
      source v b (j+1)=cfg (p+1) ((group (n+1)).tail++A) ∧
      start v b j<time v ∧ time v<start v b (j+1)) ∧
    Rings x ∧ Two.steady x ∧ ¬Two.alarm.eventually x ∧ ¬alarmBit.eventually x := by
  have f := no v b h
  refine ⟨occupied v b h,notScheduled v b h,crossing v b h,?_⟩
  rw [encoded]
  exact ⟨Shell.silent f,Two.silentInput f,fun u => Bool.false_ne_true ((Two.output f).1.mp u),
    fun u => Bool.false_ne_true ((Shell.verdict f).1.mp u)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Census
