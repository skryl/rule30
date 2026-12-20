import Rule30.TrackSpoolDuoPathRelease

/-! One abstract instruction preserves chunk boundaries and the
usable head of the exact binary tape. Its cyclic-tag duration
depends on which command kind is reached and on the actual tape. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 600000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  {v : Layout n} {w : List (Cell n)}

def word (v : Layout n) := (Twin.symbols n).raw (Twin.controller p) (flat v)
def config (v : Layout n) := Switch.source (Twin.payload p) (word p v)
def price (q : Fin n) (v : Layout n) :=
  let P := Twin.payload p
  cost P (word p v) + if Twin.mode (p q)=.prefix then
    cost P (word p (checkpoint p q v)) else 0

def State (v : Layout n) (w : List (Cell n)) :=
  Twin.Holds s w ∧ Valid v ∧ Packed true w (flat v) ∧
    Forecast.Front (Twin.symbols n) (Twin.controller p) w (word p v)

theorem next (v' : Layout n) (e : Ready (Twin.controller p) w)
    (d : Packed true w (flat v)) (live : Track.kind (Twin.controller p) w≠.halt)
    (f : Forecast.Front (Twin.symbols n) (Twin.controller p) w (word p v))
    (g : flat v'=nextFrame (Twin.symbols n) (Twin.controller p)
      (mode (Twin.controller p) w (flat v)) (flat v)) :
    let c := Twin.controller p
    let a := Twin.symbols n
    Packed true (Track.step c w) (flat v') ∧
    Forecast.Front a c (Track.step c w) (word p v') ∧
    iterateSource CTS.next (config p v) (cost (Twin.payload p) (word p v))=config p v' := by
  obtain ⟨k,b⟩ := fresh (Twin.symbols n) (Twin.controller p) (Twin.nonempty p) d e live
  have j : word p v'=Herald.written (Twin.payload p) (word p v) := by
    rw [word,g]
    exact b
  dsimp only
  rw [g,config,config,j]
  exact ⟨k,Forecast.returns _ _ (Twin.nonempty p) e f live,
    matchSource _ _ (Twin.nonempty p) d e⟩

theorem pre (a : Twin.Holds s w) :
    flat (checkpoint p s.pc v)=nextFrame (Twin.symbols n) (Twin.controller p)
      (mode (Twin.controller p) w (flat v)) (flat v) := by
  rw [checkpoint,flowFlat,mode,Twins.kind p s a]
  exact (localPrep p s.pc _ _ _).symm

theorem releaseEq (k : Twin.mode (p s.pc)=.prefix) (a : Twin.Holds s w) (h : Valid v)
    (e : Ready (Twin.controller p) (Track.step (Twin.controller p) w))
    (d : Packed true (Track.step (Twin.controller p) w) (flat (checkpoint p s.pc v))) :
    let u := Track.step (Twin.controller p) w
    let t := flat (checkpoint p s.pc v)
    flat (operation p s.pc (tested p s) v)=nextFrame (Twin.symbols n) (Twin.controller p)
      (mode (Twin.controller p) u t) t := by
  have z := second p s a k
  have j := broadcast d (fun x l => (e.2.1 x l).trans z.1) (e.2.2.2 z.1)
  have b := j.trans z.2
  have c := uniform d (fun x l => (e.2.1 x l).trans z.1)
  dsimp only
  rw [operation,if_pos k,mode,z.1,b]
  exact sendFlat p (flowValid p _ _ h) c b

theorem execute (d : State p s v w) (l : ¬Two.stopped p s) :
    let v' := operation p s.pc (tested p s) v
    State p (Two.step p s) v' (Twin.advance p w) ∧
    iterateSource CTS.next (config p v) (price p s.pc v)=config p v' := by
  obtain ⟨a,h,g,f⟩ := d
  have rw₀ := (Twin.simulation p s w a).1
  have e : Ready (Twin.controller p) w := rw₀ 0 (Twin.occupied a)
  have live := fun k => l ((terminal p s a).mp k)
  have e' := readyNext (Twin.symbols n) _ (Twin.nonempty p) g e live rw₀
  obtain ⟨b,j,z⟩ := next p _ e g live f (pre p s a)
  have v₀ := (Twin.instruction p s w a l).1
  have h₀ := validOp p s.pc (tested p s) h
  dsimp only
  by_cases k : Twin.mode (p s.pc)=.prefix
  · obtain ⟨r,y,x⟩ := next p _ e' b (by rw [(second p s a k).1];decide) j
      (releaseEq p s k a h e' b)
    rw [price,if_pos k,Code.plus,z,x]
    refine ⟨⟨v₀,h₀,?_⟩,rfl⟩
    rw [Twin.advance,Twins.kind p s a,if_pos k]
    exact ⟨r,y⟩
  rw [price,if_neg k,Nat.add_zero]
  refine ⟨⟨v₀,h₀,?_⟩,?_⟩
  · rw [Twin.advance,Twins.kind p s a,if_neg k,operation,if_neg k]
    exact ⟨b,j⟩
  rw [operation,if_neg k]
  exact z

end Rule30.TrackSpool.Duo.Twins.Path
