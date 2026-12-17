import Rule30.TrackCrossedTapes

/-! A complete two-record read for nine input letters and a prefix
result with arbitrarily many later records. No restriction is imposed
on the seven other input letters. -/
namespace Rule30.TrackCrossed
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (view)
set_option Elab.async false
set_option maxHeartbeats 1800000

def payload := TrackFork.program true
def supplied (w : Word) :=
  TrackFork.expansion true (atIndex w 2) ++ TrackFork.expansion true (atIndex w 6)

theorem begins (w : Word) (t : Nat) (l : w.length=4*t+1) (r : 2≤t) :
    ∃u : Word,u.length=t-2 ∧
      Code.epoch (TrackKiln.source payload w) 4=
        Weave.start (Track.machine payload).compile
          (false,supplied w ++ u.flatMap (TrackFork.expansion true)) := by
  obtain ⟨v,e,q,f⟩ := Track.residue payload w 0 t (by simpa using l)
  have a : v[0]?=w[2]? := f 0
  have b : v[1]?=w[6]? := f 1
  cases v with
  | nil => simp at q;omega
  | cons c v =>
    cases v with
    | nil => simp at q;omega
    | cons d v =>
      have g : atIndex w 2=c := by rw [atIndex,←a];rfl
      have h : atIndex w 6=d := by rw [atIndex,←b];rfl
      refine ⟨v,by simp at q;omega,?_⟩
      rw [TrackBrake.canonical,show 4=2*2 by decide,Weave.at_round,
        Weave.Machine.simulated,e,supplied,g,h,List.flatMap_cons,List.flatMap_cons,
        List.append_assoc]
      rfl

theorem follows {w v : Word}
    (e : Code.epoch (TrackKiln.source payload w) 4=
        Weave.start (Track.machine payload).compile (false,v)) :
    (Code.epoch (TrackKiln.source payload w) 5).tape=TrackKiln.ledger v ∧
    (Code.epoch (TrackKiln.source payload w) 6).tape=Weave.input (Track.thin v) := by
  constructor
  · rw [Code.epoch,e,Weave.first]
    exact TrackKiln.middle _ _
  rw [Code.epoch,Code.epoch,e,Weave.first,Weave.second]
  change (Weave.start _ (Weave.turn (Track.machine payload).compile (false,v))).tape=_
  rw [Weave.Machine.exactly,Track.halve]
  rfl

def tape (x : Row) (n k : Nat) :=
  if k≤4 then scan x n k else if k=5 then tapeY (view x 284) else tapeX (view x 1152)

theorem six (w : Word) (l : w.length=9) :
    let s := TrackKiln.source payload w
    inlet (row w) w.length=s.tape ∧
    ∀ k,k≤6 → tape (row w) w.length k=(Code.epoch s k).tape := by
  have g := early w (by omega)
  obtain ⟨u,h,e⟩ := begins w 2 l (by decide)
  obtain rfl := List.length_eq_zero_iff.mp (show u.length=0 from h)
  rw [List.flatMap_nil,List.append_nil] at e
  have f := follows e
  have z := ordinary_words w
  refine ⟨g.1,?_⟩
  intro k b
  dsimp only [tape]
  by_cases p : k≤4
  · rw [if_pos p]
    exact g.2 k p
  rw [if_neg p]
  rcases show k=5 ∨ k=6 by omega with rfl|rfl
  · rw [if_pos rfl];exact z.1.trans f.1.symm
  rw [if_neg (by decide)]
  exact z.2.trans f.2.symm

theorem extends_thin (x y : Word) :
    ∃z,Track.thin (x++y)=Track.thin x++z := by
  induction x using Track.thin.induct with
  | case1 => exact ⟨Track.thin y,rfl⟩
  | case2 a =>
    cases y with
    | nil => exact ⟨[],rfl⟩
    | cons b y => exact ⟨Track.thin y,rfl⟩
  | case3 a b x ih =>
    obtain ⟨z,v⟩ := ih
    refine ⟨z,?_⟩
    rw [List.cons_append,List.cons_append,Track.thin,v,Track.thin]
    rfl

theorem longer (w : Word) (t : Nat) (l : w.length=4*t+1) (r : 2≤t) :
    let s := TrackKiln.source payload w
    (∀ k,k≤4 → tape (row w) w.length k=(Code.epoch s k).tape) ∧
    (∀ k,5≤k → k≤6 → ∃u,(Code.epoch s k).tape=tape (row w) w.length k++u) := by
  have g := early w (by omega)
  obtain ⟨v,_,e⟩ := begins w t l r
  have f := follows e
  have z := ordinary_words w
  constructor
  · intro k h
    rw [tape,if_pos h]
    exact g.2 k h
  intro k a b
  rcases show k=5 ∨ k=6 by omega with rfl|rfl
  · refine ⟨TrackKiln.ledger (v.flatMap (TrackFork.expansion true)),?_⟩
    rw [f.1,tape,if_neg (by decide),if_pos rfl,z.1,TrackKiln.ledger,List.flatMap_append]
    rfl
  obtain ⟨u,c⟩ := extends_thin (supplied w) (v.flatMap (TrackFork.expansion true))
  refine ⟨Weave.input u,?_⟩
  rw [f.2,c,tape,if_neg (by decide),if_neg (by decide),z.2,Weave.input,List.flatMap_append]
  rfl

end Rule30.TrackCrossed
