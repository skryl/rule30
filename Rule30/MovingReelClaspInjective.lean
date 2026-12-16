import Rule30.MovingReelClaspScan

/-!
The initial row distinguishes all input states, including those that
cause a report before transmission of the data. This argument uses
the westward initial code, independently of the receiver's decision.
-/
namespace Rule30.MovingReel.Clasp
open Ballot (Code seed line strip clear)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
  (pull load splice)
open Needle (word)

variable {x y : Option Bool} {u v : Code} {m : Nat}

theorem tail (f : seed (x::u)=seed (y::v)) : x=y ∧ seed u=seed v := by
  have p (a : Option Bool) (t : Code) : port (seed (a::t))=a :=
    pins (Ballot.read ..)
  have e : x=y := (p x u).symm.trans ((congrArg port f).trans (p y v))
  subst y
  have g : load (line x) 143 (seed u)=load (line x) 143 (seed v) := by
    funext j
    by_cases l : j<6
    · change Ballot.push x (seed u)=Ballot.push x (seed v) at f
      rw [←strip x _ _ l,f,strip x _ _ l]
    have h (w : Code) := (pull (line x) 143 (seed w)).2 0 (Nat.zero_le _) j (by omega)
    exact (h u).trans (h v).symm
  have r := congrArg (fun z=>run z 143) g
  dsimp only at r
  rw [(pull ..).1,(pull ..).1] at r
  refine ⟨rfl,?_⟩
  funext j
  by_cases l : j≤ -40
  · have a := congrFun r j
    rw [splice,splice,if_pos l,if_pos l] at a
    exact a
  exact (clear u j (by omega)).trans (clear v j (by omega)).symm

def closed (u : Code) := u.getLast?≠some none

theorem shorter (h : closed (x::u)) : closed u := by
  cases u with
  | nil => exact fun e=>by contradiction
  | cons _ _ => exact h

theorem blankOnly (h : closed u) (e : seed u=seed []) : u=[] := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have g := tail (e.trans base.symm)
    rw [g.1,ih (shorter h) g.2] at h
    exact False.elim (h rfl)

theorem distinct (a : closed u) (b : closed v) (h : seed u=seed v) : u=v := by
  induction u generalizing v with
  | nil => exact (blankOnly b h.symm).symm
  | cons x u ih =>
    cases v with
    | nil => exact blankOnly a h
    | cons y v =>
      have d := tail h
      rw [d.1,ih (shorter a) (shorter b) d.2]

variable (p : Fin m → Two.Instr (Fin m)) {s t : Two.Config (Fin m)}

theorem finalSlot (s : Two.Config (Fin m)) : closed (tape p (word s)) := by
  let a := Spool.alphabet (Needle.alphabet m)
  let v := frames p (word s)
  have h : Spool.bits a v≠[] := by
    have g : 0<v.length := by unfold v frames Spool.finish;simp;omega
    intro e
    have d := congrArg List.length e
    rw [List.length_nil,Spool.span] at d
    exact (Nat.ne_of_gt (Nat.mul_pos (by unfold Spool.width;omega) g)) d
  change closed (gate _ _++(header++(Spool.bits a v).map some))
  have e : (Spool.bits a v).getLast?=some ((Spool.bits a v).getLast h) := List.getLast?_eq_getLast h
  simp [closed,e]

theorem injective (h : row p (word s)=row p (word t)) : s=t := by
  have e := distinct (finalSlot p s) (finalSlot p t) h
  have d := congrArg seek e
  rw [tape,tape,locate,locate] at d
  rw [tape,tape] at e
  have g := List.append_inj_right (List.append_inj_right e d) rfl
  rw [message,message,List.map_inj_right (fun _ _=>Option.some.inj)] at g
  exact Needle.source p (congrArg Nine.train g)

end Rule30.MovingReel.Clasp
