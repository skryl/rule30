import Rule30.TrackSpoolDuoStrikeRun
import Rule30.TrackSpoolForecastMask

/-! Focus the causal test on an essential source high. This
raw position survives the next thinning and names the leading
letter of the second command output. -/
namespace Rule30.TrackSpool.Duo.Strike
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 270000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def tagIndex (u : Word) (b : α) :=
  2^(Herald.depth u+2)*Forecast.address a b + 2^(Herald.depth u+1)

def Responds (w : List α) (x : Row) (z : Int) (b : Bool) :=
  let v := frame w
  let n := v.length
  let m := mode c w v
  let first := observed a c x z n 1
  let t := time a c n 1
  let y := run x (time a c n 2)
  answer a c y z n=b ∧
    ∃ t₀ ts,Track.step c (Track.step c w)=t₀::ts ∧
      let i := tagIndex a first t₀
      first[i]?=some true ∧
      ∃r,HighAt a c m v i r ∧
        let k := (header a c m.broadcast v).length+r
        let y' := replay a c x z n k
        run x t (z-↑k+↑t)=true ∧
        branchBit a c y' z n=branchBit a c y z n ∧
        answer a c y' z n=(!b)

variable {a c} {x : Row} {z : Int} {w : List α}

theorem witness (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (d : Installed a c x z (frame w)) (safe : Weave.Counter.Safe c w)
    (l : Track.kind c w≠.halt) (f : Track.kind c (Track.step c w)=.broadcast) :
    Responds a c w x z ((Track.step c w).any c.flag) := by
  have h : w≠[] := by intro k;subst w;exact l rfl
  obtain ⟨s,v,rfl⟩ := List.exists_cons_of_ne_nil h
  have p := Track.initial h
  have e : Ready c (s::v) := safe 0 h
  have e' := readyNext a c ne p e l safe
  have g := broadcast ne d p (by simp) e l e' f
  refine ⟨g,?_⟩
  have a₀ : observed a c x z (frame (s::v)).length 1=
      Herald.written (a.program c) (a.input c (s::v)) :=
    (d.start e 1).trans (firstCommand a c ne z p (by simp) e)
  have q := Forecast.returns a c ne e (Forecast.load a c h) l
  rw [←a₀] at q
  obtain ⟨u,us,b,r⟩ := Forecast.nextBit a c ne e' q (by rw [f];decide)
  have k := (r (Forecast.address a u) (a.inside _)).mpr rfl
  refine ⟨u,us,b,k,?_⟩
  obtain ⟨r',a',d',f',i'⟩ := causal d p (by simp) k
  rw [g] at i'
  exact ⟨r',a',d',f',i'⟩

end Rule30.TrackSpool.Duo.Strike
