import Rule30.MovingReelGaugeSingleton
import Rule30.CouplerBeaconResult

/-!
A physical OR of the positions read on an active Track substitution.
This is one supplied sweep. The common sampled site is the head of
a genuine phase-five cyclic command, including on the stop pass.
-/
namespace Rule30.MovingReel.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin.Track
open Coupler.Beacon (Pass cell slot signal bit fromTape commandAt Fires fired)

def reads (v : Word) := thin v.tail
def startPass (v : Word) := seed (reads v)

variable {v : Word} {i : Nat} {b : Bool}

theorem propagated (h : v[2*i+1]?=some b) :
    run (startPass v) (143*i+132) 5=b := by
  have g : (reads v)[i]?=some b := by rw [reads,thin_tail,h]
  have l : i<(reads v).length := by
    apply Nat.lt_of_not_le
    intro e
    rw [List.getElem?_eq_none e] at g;contradiction
  have e : reads v=(reads v).take i++b::(reads v).drop (i+1) := by
    rw [List.getElem?_eq_getElem l] at g
    rw [←Option.some.inj g,←List.drop_eq_getElem_cons l,List.take_append_drop]
  have q := (pins ((reads v).take i) b ((reads v).drop (i+1))).2.1
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt l),←e] at q
  rw [startPass,run_add]
  exact q

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u : Word}

def wireTime := 143*slot a+132

structure Activated (w : List α) (u : Word) (h : Nat) (v : Word) : Prop where
  pass : Pass a c w u h v
  physical : run (startPass v) (wireTime a) 5=bit c w
  ordinary : Fires (a.program c) u (commandAt a (a.program c) u (h+1))
    (run (startPass v) (wireTime a) 5)
  alarm : heard (startPass v) (143*(reads v).length+163) (kind c w=.halt)

theorem activate (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : Ready c w) (r : a.Represents c w u) : ∃h v,Activated a c w u h v := by
  obtain ⟨s,p,rfl⟩ := r
  obtain ⟨t,f,g⟩ := trace c (a.extra c) ne hw p
  obtain ⟨h,m,z⟩ := entry_case a c w
  have d := a.end_offset c f
  rw [m,z] at d
  have y := finish_mod d
  obtain ⟨v,j,l⟩ := fromTape (a.program c) _ _ y
  have q : live (entry c w)=bit c w := by
    rw [Bool.eq_iff_iff,entry_live,bit,decide_eq_true_iff]
  have x : reads v=a.scan c (entry c w) s := by
    apply List.ext_getElem?
    intro i
    rw [reads,thin_tail,l,Alphabet.scan,m,z]
  have wv : v[Coupler.Beacon.cell a]?=some (bit c w) := by
    rw [Coupler.Beacon.cell,←thin_tail,←reads,x,←q]
    exact Coupler.Beacon.signal a c f
  have e : run (startPass v) (wireTime a) 5=bit c w := propagated wv
  have h0 : kind c w=.halt → live (entry c w)=false := by
    intro o;rw [entry,o];rfl
  refine ⟨h,v,⟨y,j,wv,selected _ _ _ y,?_⟩,e,?_,?_⟩
  · have t0 : Select (a.program c) (a.raw c s) h =
        (a.scan c (entry c w) s).flatMap (emit (a.program c)) := by rw [Select,Alphabet.scan,m,z]
    rw [Coupler.Beacon.Outcome,t0]
    by_cases dead : kind c w=.halt
    · obtain ⟨n,k⟩ := a.scan_stop c f (h0 dead)
      rw [if_pos dead,k,Alphabet.zero_emit]
      exact ⟨_,rfl⟩
    rw [if_neg dead,a.scan_live c f ((entry_live c w).mpr dead),a.restore]
    exact ⟨_,g dead,rfl⟩
  · rw [e];exact fired a j wv
  have test : (kind c w=.halt)=(true∉reads v) := by
    apply propext
    constructor
    · intro dead
      obtain ⟨n,k⟩ := a.scan_stop c f (h0 dead)
      rw [x,k]
      simp [Z]
    intro no
    apply Classical.byContradiction
    intro liveRun
    have a1 := Coupler.Beacon.signal a c f
    rw [←x,(entry_live c w).mpr liveRun] at a1
    exact no (List.mem_of_getElem? a1)
  rw [test];exact report _

end Rule30.MovingReel.Gauge
