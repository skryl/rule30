import Rule30.WatchHeadCanalBeatSimulation

/-! The eastern end marker determines the height band. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)
open Bell.Crest.Scan.Split.Grid.Series (stageMember injective)
open Compare.Series (lastSlot)

abbrev location := Bell.Crest.Scan.Split.Grid.Series.port
def tip (h : Nat) : Int := 1+↑(ask (location h (lastSlot h)))

variable {i j d t h k : Nat} {a b : Bank}

theorem before (g : i<j) : ask i<ask j := by
  unfold ask;split <;> split <;> omega

theorem indexed (p : ask i=ask j) : i=j := by
  unfold ask at p;split at p <;> split at p <;> omega

theorem visible (a : Bank) (k : Nat) :
    layout a (1+↑(ask (location a.h k)))=true ↔
      k=lastSlot a.h ∨ a.mask[k]?=some true := by
  change board _ _ _=true ↔ k=Bell.Crest.Scan.Split.Grid.Series.top a.h ∨ _
  rw [raised,←stageMember,pins,List.mem_map]
  constructor
  · rintro ⟨v,t,e⟩
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp t
    exact ⟨u,f,injective _ (indexed e)⟩
  rintro ⟨u,f,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨_,f,rfl⟩,rfl⟩


theorem endOf (a : Bank) : Rightmost (layout a) (fun _ => false) (tip a.h) := by
  constructor
  · rw [tip,(visible a _).mpr (Or.inl rfl)];simp
  intro i l
  unfold tip at l
  cases v : layout a i with
  | false => rfl
  | true =>
    rw [show i=1+↑(i-1).toNat by omega,layout] at v
    obtain ⟨k,p,e⟩ := List.mem_map.mp ((raised _ _ _).mp v)
    have u : ask k≤ask (location a.h (lastSlot a.h)) := monotone (Compare.Series.upper a k p)
    omega

theorem outside (t : Nat) : run (fun _ => false) t=(fun _ => false) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem nextTip (l : h<k) : tip h<tip k := by
  have g := before (Nat.lt_of_lt_of_le (separated l) (increasing k (Nat.zero_le (lastSlot k))))
  unfold tip location;unfold lastSlot at *;omega

theorem ahead (a : Bank) (d : Nat) :
    Rightmost (run (layout a) d) (fun _ => false) (tip a.h+↑d) := by
  have p := (endOf a).after d
  rwa [outside] at p


theorem cancel (e : run (layout a) (d+t)=run (layout b) t) :
    run (layout a) d=layout b := by
  rw [run_add] at e
  apply Classical.byContradiction
  intro h
  apply run_ne_of_bounded (r:=max (tip a.h+d) (tip b.h)) h _ t e
  intro i l
  rw [(ahead a d).2 i (by omega),(endOf b).2 i (by omega)]

theorem age (e : run (layout a) d=layout b) : d=0 ∧ a.h=b.h ∨ a.h<b.h := by
  have g := ahead a d
  rw [e] at g
  have z := g.unique (endOf b)
  rcases Nat.lt_trichotomy a.h b.h with l|l|l
  · exact Or.inr l
  · exact Or.inl ⟨by rw [l] at z;omega,l⟩
  have := nextTip l;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
