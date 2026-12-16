import Rule30.TrackFlagCruiseMarked

/-! Every reset and every armed high agrees with the speed-two
detector. Both Boolean states and all reports agree at every tick. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open DoubleRelay.Bobbin.Track
open Raw (remember rings)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {w z : Word} {u i : Nat} {r : Bool}

theorem keep (b : Starts p) (g : signal p ((Queue.code p).row w) u=true)
    (h : u%3=0 ∨ armed (signal p ((Queue.code p).row w)) u=true) :
    picked p ((Queue.code p).row w) u=true := by
  rcases (high p w u).mp g with ⟨v,rfl⟩|⟨v,j,r,l,rfl,_⟩
  · exact shallow b (.reset v) (by decide) g
  by_cases d : j+1≤2
  · exact shallow b (.photo v j r l) d g
  have c : day p v j r%3=if r then 2 else 1 := signs ..
  have f := h.resolve_left (by cases r <;> simp at c <;> omega)
  exact deep l (by omega) g (firstSince l f)

theorem sameLetter (b : Starts p) {t : Nat} {v : Int}
    (a : message p ((Queue.code p).row w) t=some v ∨
      Raw.message p ((Queue.code p).row w) t=some v)
    (r : v= -2 ∨ remember (Raw.message p ((Queue.code p).row w)) t=true) :
    message p ((Queue.code p).row w) t=Raw.message p ((Queue.code p).row w) t := by
  obtain ⟨u,rfl⟩ : ∃u,t=P p*u := by
    rcases a with h|h
    · obtain ⟨e,d,k⟩ := event h
      exact k.strobe
    obtain ⟨e,d,k⟩ := Raw.event h
    exact k.strobe
  have f : signal p ((Queue.code p).row w) u=true ∧ v=1-↑(Raw.drop p (P p*u)) := by
    rcases a with h|h
    · exact ⟨subset (by rw [picked,h];rfl),signed h⟩
    have g : Raw.picked p ((Queue.code p).row w) u=true := by rw [Raw.picked,h];rfl
    exact ⟨Raw.subset g,Option.some.inj (h.symm.trans (Raw.signed g))⟩
  have h : u%3=0 ∨ armed (signal p ((Queue.code p).row w)) u=true := by
    rcases r with h|h
    · left
      have y := f.2
      simp only [Raw.drop,Nat.mul_div_cancel_left _ (pos p)] at y
      split at y
      · assumption
      split at y <;> omega
    right
    rwa [Raw.recall,Raw.state b] at h
  have y := keep b f.1 h
  rw [picked,Option.isSome_iff_exists] at y
  obtain ⟨k,y⟩ := y
  rw [y,signed y,Raw.signed (Raw.keep b f.1 h)]

theorem paired (b : Starts p) {t : Nat}
    (r : remember (Raw.message p ((Queue.code p).row w)) t=true) :
    message p ((Queue.code p).row w) t=Raw.message p ((Queue.code p).row w) t := by
  cases a : message p ((Queue.code p).row w) t with
  | some v => rw [←a];exact sameLetter b (.inl a) (.inr r)
  | none =>
    cases h : Raw.message p ((Queue.code p).row w) t with
    | none => rfl
    | some v => rw [←a,←h];exact sameLetter b (.inr h) (.inr r)

theorem state (b : Starts p) (w : Word) (t : Nat) :
    remember (message p ((Queue.code p).row w)) t=
    remember (Raw.message p ((Queue.code p).row w)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Raw.remember,Raw.remember,ih]
    cases r : remember (Raw.message p ((Queue.code p).row w)) t with
    | true => rw [paired b r]
    | false =>
      by_cases h : message p ((Queue.code p).row w) t=some (-2) ∨
          Raw.message p ((Queue.code p).row w) t=some (-2)
      · rw [sameLetter b h (.inl rfl)]
      rw [not_or] at h
      simp [h.1,h.2]

theorem same (b : Starts p) (w : Word) (t : Nat) :
    rings (message p ((Queue.code p).row w)) t=
    rings (Raw.message p ((Queue.code p).row w)) t := by
  rw [Raw.rings,Raw.rings,state b]
  cases r : remember (Raw.message p ((Queue.code p).row w)) t with
  | false => rfl
  | true => rw [paired b r]

theorem result (b : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ rings (message p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [same b]
  exact Raw.result b w cut

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ rings (message Fixed.source x) t=true) ↔ Two.CM.Terminates p s :=
  (result (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ rings (message Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s :=
  (result (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Glide.Cruise
