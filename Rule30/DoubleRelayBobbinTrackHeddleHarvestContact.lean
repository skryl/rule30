import Rule30.DoubleRelayBobbinTrackHeddleHarvestClock

/-! A stationary nine-tick signal on the edited path. All sliding
windows, including those crossing the intervention, are accounted
for. The future contacts continue for every eastern continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (east : Row)

def signal (t : Nat) :=
  (∀i:Nat,i<8 → event east (t+i) 3=false) ∧ event east (t+8) 3=true

theorem after (t : Nat) :
    signal east (44+t) ↔ Pace.signal (recovered east) t := by
  simp only [signal,Pace.signal,Nat.add_assoc,later]

/-- On both sides of the new low the third column has a high
inside the prospective eight-low window. -/
theorem blocked (t : Nat) (l : 25≤t) (r : t<44) : ¬signal east t := by
  have g : ∀j,t≤j → j<t+8 → event east j 3=true → ¬signal east t := by
    intro j a b z q
    have u := q.1 (j-t) (by omega)
    rw [Nat.add_sub_of_le a,z] at u
    contradiction
  by_cases a : t≤33
  · by_cases b : 25<t
    · apply g 33 a (by omega)
      rw [early _ _ (by decide)]
      exact ((held east false false).cycle 3).result.2.1
    rw [show t=25 by omega]
    have p := detect east false false 0 (by decide)
    have z : (state false false 4).tape.head?≠some true := by decide
    intro d
    apply z
    apply p.mp
    rcases d with ⟨u,v⟩
    refine ⟨?_,?_⟩
    · intro i k
      have e := u i k
      rw [early _ _ (by omega)] at e
      exact e
    rw [early _ _ (by decide)] at v
    exact v
  by_cases b : t≤36
  · apply g 36 b (by omega)
    rw [show 36=34+2 by decide,late]
    exact (Pace.channel ((held east false false).cycle 3) false).2
  apply g 44 (by omega) (by omega)
  rw [show 44=44+0 by decide,later]
  exact (restored east).result.2.1

theorem alteredContact (t : Nat) (l : 25≤t) (r : t<date 14+2) :
    signal east t ↔ ∃k,t=date k+2 ∧ (altered k).tape.head?=some true := by
  unfold date at r
  constructor
  · intro q
    have a : 44≤t := Nat.le_of_not_lt (fun z => blocked _ _ l z q)
    have p := (after east (t-44)).mp (by rwa [Nat.add_sub_of_le a])
    have b := ((Pace.report (restored east) _).mp p).1
    let k := (t-44)/11+2
    have f : t=date k+2 := by unfold date k;omega
    refine ⟨k,f,?_⟩
    rw [edited east k (by unfold k;omega),
      show date k=44+(11*((t-44)/11)+1) by unfold date k;omega,later]
    rw [show t-44=11*((t-44)/11)+3 by omega,contact (restored east)] at p
    exact congrArg some p
  rintro ⟨k,rfl,p⟩
  match k with
  | 0 => exact False.elim ((show (altered 0).tape.head?≠some true by decide) p)
  | 1 => exact False.elim ((show (altered 1).tape.head?≠some true by decide) p)
  | n+2 =>
    unfold date at *
    rw [edited east _ (by omega),date,
      show 23+11*(n+2)=44+(11*n+1) by omega,later] at p
    rw [show 23+11*(n+2)+2=44+(11*n+3) by omega,after,contact (restored east)]
    exact Option.some.inj p

theorem again (t : Nat) (l : 55≤t) (h : signal east t) :
    (∀u,t<u → u<t+22 → ¬signal east u) ∧
    ∃u,t+22≤u ∧ u≤t+55 ∧ signal east u := by
  have a := (after east (t-44)).mp (by rwa [Nat.add_sub_of_le (by omega)])
  obtain ⟨b,u,i,j,q⟩ := Pace.again (restored east) (by omega) a
  refine ⟨?_,44+u,by omega,by omega,(after east u).mpr q⟩
  intro v c d z
  apply b (v-44) (by omega) (by omega)
  exact (after east (v-44)).mp (by rwa [Nat.add_sub_of_le (by omega)])

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
