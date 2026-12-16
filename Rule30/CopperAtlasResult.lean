import Rule30.CopperAtlasVeto

/-! The generated marker and the stationary signal agree. The two-high branch can execute any payload later, with no marker or signal even if it eventually empties. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
variable (p : Program) (w : Word)
open Repetition
variable (a b : Bool)

def Contains (c : Clock) (x : Row) :=
  ∃j v, parse c (rawSize p w) x j v=true ∧ Flag.carries v

theorem decoded (i : Nat) (h : live (program p) (input p w a b) i) :
    let c := sender p w a b
    let y := c.row (strobe p w a b i)
    parse c (rawSize p w) y i (current p w a b i).tape=true ∧
      (Contains p w c y ↔ detected (current p w a b i)) := by
  let c := sender p w a b
  obtain ⟨_,u,l⟩ := Queue.Binary.reaches (c:=c) rfl h
  have r := (Queue.Binary.parsed c u l i (current p w a b i).tape).mpr ⟨rfl,rfl⟩
  refine ⟨r,?_,fun z => ⟨_,_,r,z⟩⟩
  rintro ⟨j,v,f,g⟩
  obtain ⟨rfl,rfl⟩ := (Queue.Binary.parsed c u l j v).mp f
  exact g

theorem firstMark (h : active a b) :
    let c := sender p w a b
    let y := fun i => c.row (strobe p w a b i)
    Contains p w c (y (birth p w a)) ∧ ∀i<birth p w a, ¬Contains p w c (y i) := by
  have z := beforeStop p w a b
  have f (i : Nat) (u : i≤birth p w a) := decoded p w a b i
    (fun j v => low p w a b j (by omega))
  exact ⟨(f _ (Nat.le_refl _)).2.mpr (onset p w a b h).1,
    fun i u g => (onset p w a b h).2 _ u ((f i (Nat.le_of_lt u)).2.mp g)⟩

theorem payload (i : Nat) (h : live p w i) :
    let c := sender p w true true
    let j := inner p w i
    let y := c.row (strobe p w true true j)
    parse c (rawSize p w) y j (encode (state p w i).tape)=true ∧ ¬Contains p w c y := by
  obtain ⟨f,g⟩ := decoded p w true true _ (high p w i h)
  rw [execute] at f
  exact ⟨f,fun z => never p w _ (g.mp z)⟩

theorem exactSignal :
    let s := start p w a b
    let x := (encoding p).row (a::b::w)
    (Watched.alarm.eventually x ↔ Halts CTS.next detected s) ∧
    (Failed (run x) 0 ↔ Halts CTS.next detected s) ∧
    (Failed (run x) 0 ↔ active a b) ∧
    (Halts CTS.next halted s ↔ Failed (run x) 0 ∨ Halts CTS.next halted (CTS.initial p w)) := by
  refine ⟨((simulation p).correct (begins p w a b)).symm,?_⟩
  dsimp only
  rw [installed]
  have z : Failed (run (seed p w a b)) 0 ↔ active a b :=
    ((layout p w a b).decision a b).2
  exact ⟨z.trans (marker p w a b).symm,z,by rw [z,stops]⟩

theorem intervening (e : active a b) :
    let x := (encoding p).row (a::b::w)
    let j := send p w
    let k := stop p w a b
    let t := time p w a b
    let u := date p w a b
    t (birth p w a)<book p w a b ∧ book p w a b<tick p w a b ∧
    emitted p w a b<t (j+1) ∧ t (j+1)<t k ∧ t k<u ∧
    live (program p) (input p w a b) k ∧ halted (current p w a b k) ∧
    First x 0 u ∧ Broken (run x) 0 (u+1) := by
  dsimp only
  rw [installed]
  have g := (layout p w a b).reported a b e
  refine ⟨rising p w a b _ _ ?_ ?_,rising p w a b _ _ ?_ ?_,sourceTime p w a b,
    rising p w a b _ _ ?_ (low p w a b),timely p w a b e,low p w a b,
    empty p w a b e,g.1,g.2.2⟩
  · unfold birth index;split <;> omega
  · intro i l;exact ready p w a b i (by unfold send;omega)
  · unfold send;omega
  · intro i l;exact ready p w a b i (by omega)
  unfold stop enter finish;omega

theorem diagnostic (u v : Bool) :
    let s := layout p w a b
    let y := s.trial a b u v
    ((∃t,hit (y t) 0) ↔ active u v) ∧
    (active u v → hit (y (date p w a b)) 0 ∧ ∀t<date p w a b, ¬hit (y t) 0) :=
  ⟨(layout p w a b).diagnostic a b u v,(layout p w a b).onset a b u v⟩

end Rule30.Copper.Atlas
