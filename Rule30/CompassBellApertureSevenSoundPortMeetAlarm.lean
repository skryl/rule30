import Rule30.CompassBellApertureSevenSoundPortMeetClock

/-! The every-tick observer. The ordinary 0010 alarm suffices, as
does a low immediately east of the four-site 1001 pulse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def missing (x : Row) := gate x && !x 0
def stopped (x : Row) := ∃ t,missing (run x t)=true

structure FirstLoss (x : Row) (t : Nat) : Prop where
  earlier : ∀u<t, Regular (run x u) u
  due : t%13=12
  on : gate (run x t)=true
  low : run x t 0=false
  hit : Sound.alarmBit.fires (run x t)

variable {x : Row} {m n t : Nat}

theorem Regular.intact (h : Regular x t) : missing x=false := by
  have a := h.gated
  unfold missing
  cases g : gate x <;> cases v : x 0 <;> simp [tick,g,v] at a ⊢

theorem FirstLoss.first (h : FirstLoss x t) :
    tick (run x t)=false ∧ missing (run x t)=true ∧
    ∀u<t, missing (run x u)=false ∧ ¬Sound.alarmBit.fires (run x u) := by
  simp only [tick,missing,h.low,h.on]
  exact ⟨rfl,rfl,fun u l=>⟨(h.earlier u l).intact,(h.earlier u l).silent⟩⟩

theorem FirstLoss.copy {y : Row} (h : FirstLoss x t)
    (g : ∀u≤t,∀i : Int,-4≤i → i≤0 → run x u i=run y u i) : FirstLoss y t := by
  have e := g t (by omega)
  refine ⟨fun u l=>(h.earlier u l).copy (g _ (by omega)),h.due,?_,?_,?_⟩
  · rw [gate,←e _ (by decide) (by decide),←e _ (by decide) (by decide),
      ←e _ (by decide) (by decide),←e _ (by decide) (by decide)]
    exact h.on
  · exact (e 0 (by decide) (by decide)).symm.trans h.low
  rw [Sound.alarmBit_iff,Sound.face,←e _ (by decide) (by decide),←e _ (by decide) (by decide),
    ←e _ (by decide) (by decide),←e _ (by decide) (by decide)]
  exact (Sound.alarmBit_iff _).mp h.hit

theorem arrival (n : Nat) : FirstLoss (east n) (contact n+1) := by
  have e := steady (n:=n) (t:=contact n) (by omega)
  have f : First (east n) 0 (contact n) := (Stride.sent n 0).1
  have v := (atZero _).mpr f.1
  have b := (Sound.inverted e v).2 3
  have k := Sound.disturbed e v (by unfold contact;omega)
  have d : (contact n+1)%13=12 := by unfold contact;omega
  have a : run (east n) (contact n+1) (-4)=true := by
    rw [run,show (-4:Int)=0-↑(3+1:Nat) by decide,b]
    simp only [ground,field,d];rfl
  rw [Sound.face,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at k
  refine ⟨fun u h=>plain (steady (by omega)),d,?_,k.2.2.2,?_⟩
  · rw [gate,a,run,k.1,k.2.1,k.2.2.1]
    rfl
  exact (Sound.alarmBit_iff _).mpr (Sound.disturbed e v (by unfold contact;omega))

theorem broken (h : n<m) : FirstLoss (row m n) (contact n+1) := by
  apply (arrival n).copy
  intro u l i g _
  exact ((flight m n u).2 _ (by unfold pin date;unfold contact at l;omega)).symm

theorem exact (m n : Nat) : Sound.alarmBit.eventually (row m n) ↔ n<m := by
  constructor
  · rintro ⟨t,g⟩
    exact Nat.lt_of_not_ge fun l=>(unbroken l t).silent g
  intro h
  exact ⟨_,(broken h).hit⟩

theorem clock (m n : Nat) : stopped (row m n) ↔ n<m := by
  constructor
  · rintro ⟨t,g⟩
    exact Nat.lt_of_not_ge fun l=>Bool.false_ne_true ((unbroken l t).intact.symm.trans g)
  intro h
  exact ⟨_,(broken h).first.2.1⟩

/-- Release the arriving western veto. Only site seven is changed. -/
theorem release (l : m≤n) :
    let x := run (row m n) (date m)
    let z := Sentry.flip x 7
    x 7=true ∧ z 7=false ∧ (∀i,i≠7 → x i=z i) ∧
    z=run (east n) (date m) ∧ ¬Sound.alarmBit.eventually x ∧
    Sound.alarmBit.fires (run z (66+1677*(n-m))) := by
  have q : run Compare.base (date m) 7=false := by
    rw [aligned,show date m%13=11 by unfold date;omega]
    decide +kernel
  have g : run (east n) (date m) 7=false := ((close l).1 _ (by unfold lane;omega)).trans q
  have u : Sentry.flip (run (row m n) (date m)) 7=run (east n) (date m) := by
    funext i
    rw [split l]
    simp only [Sentry.flip,Tower.trial]
    split <;> simp_all
  dsimp only
  rw [u]
  refine ⟨?_,g,?_,rfl,?_,?_⟩
  · rw [split l];simp [Sentry.flip,Tower.trial,g]
  · intro i e
    rw [split l,Sentry.flip,Tower.trial,if_neg e]
  · rintro ⟨i,e⟩
    rw [←run_add] at e
    exact (unbroken l _).silent e
  rw [←run_add,show date m+(66+1677*(n-m))=contact n+1 by unfold date contact;omega]
  exact (arrival n).hit

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
