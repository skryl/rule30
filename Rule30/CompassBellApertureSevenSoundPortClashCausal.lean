import Rule30.CompassBellApertureSevenSoundPortClashControl

/-! The two successive local gates on actual generated passes.
The first flipped operand changes the intermediate site. Changing
that site alone reverses the report in the following 24 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Bell.Crest.Scan

variable {m n d : Nat} {w : List Bool}

theorem inputGate (l : d≤m) (r : d≤n) :
    let x := run (row m n) (date d)
    run (test x) 3 7= !run x 3 7 := by
  have f := snapshot l r
  have h : ∀a b : Bool,(evolve (bits a b ^^^ 2^7) 3).testBit 3=
      !((evolve (bits a b) 3).testBit 3) := by decide +kernel
  have g := h (decide (d=m)) (decide (d=n))
  rw [((edited f 7).after (m:=4) 3 (by decide)) 3 (by decide),
    (f.after (m:=4) 3 (by decide)) 3 (by decide)] at g
  exact g

theorem Pop.causal (h : Pop w m n) (l : d≤m) (r : d≤n) :
    let x := powers.row (Rise.seed w)
    let y := second x d
    Rise.Ready w d ∧
    run (test (run x (date d))) 3 7= !y 7 ∧
    (y 7=false ↔ Rise.target.reports (Rise.current w d)) ∧
    (within y ↔ Rise.target.reports (Rise.current w d)) ∧
    (within (tap y) ↔ ¬Rise.target.reports (Rise.current w d)) := by
  have v := (h.live d).mpr (.inr ⟨l,r⟩)
  have u := h.display v
  have z : second (powers.row (Rise.seed w)) d 7=false ↔
      Rise.target.reports (Rise.current w d) := by
    rw [←u.2,second,emission,run_add,run_add,u.1.same,u.1.mark]
    simp
  rw [h.row] at z ⊢
  obtain ⟨a,b⟩ := operated l r
  refine ⟨v,?_,z,a.trans z,?_⟩
  · rw [second,run_add]
    exact inputGate l r
  rw [b,(switch _).1,←z];simp

theorem Pop.twoWays (h : Pop w m n) (l : m≤n) :
    let x := powers.row (Rise.seed w)
    let y := second x m
    (Sound.alarmBit.eventually x ↔ y 7=false) ∧
    (Sound.alarmBit.eventually (tap y) ↔ tap y 7=false) := by
  rw [h.row]
  have v := (reading (Nat.le_refl m) l).same
  rw [decide_eq_true rfl,←run_add] at v
  change run (Clash.row m n) (date m+3) 7=_ at v
  dsimp only [second]
  rw [exact,(switch _).1,v]
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · have a := (tiedOn m).1
    unfold second at a
    exact ⟨iff_of_false (fun e=>e rfl) (by simp),iff_of_true ⟨_,a⟩ (by simp)⟩
  rw [decide_eq_false (Nat.ne_of_lt g)]
  exact ⟨iff_of_true (Nat.ne_of_lt g) rfl,iff_of_false (earlyWestOff g) (by decide)⟩

theorem boundless (k : Nat) :
    let w := Rise.pair (2^k) (2^(k+1))
    let z := Rise.pair (2^k) (2^k)
    let x := powers.row (Rise.seed w)
    let y := powers.row (Rise.seed z)
    (∀i<k, Rise.Ready w i ∧ ¬Rise.target.reports (Rise.current w i) ∧
      Report (tap (second x i)) 24 ∧ Report (tap (second y i)) 24) ∧
    Rise.FirstPass w k ∧ Meet.FirstLoss x (date k+14) ∧
    (∀t,Meet.Regular (run y t) t) ∧
    ¬Sound.alarmBit.eventually (tap (second x k)) ∧
    Report (tap (second y k)) 24 := by
  have h : Pop (Rise.pair (2^k) (2^(k+1))) k (k+1) := Rise.counts _ _
  have g : Pop (Rise.pair (2^k) (2^k)) k k := Rise.counts _ _
  have u := h.first (j:=k) |>.mpr (.inl ⟨rfl,by omega⟩)
  dsimp only
  rw [h.row,g.row]
  refine ⟨?_,u,westFirst (by omega),tie k,earlyWestOff (by omega),tiedOn k⟩
  exact fun i l=>⟨(h.live i).mpr (.inr ⟨by omega,by omega⟩),u.1 i l,
    earlyOn l (by omega),earlyOn l l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
