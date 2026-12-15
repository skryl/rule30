import Rule30.CompassBellApertureSevenSoundPortClashRise

/-! Direct one-bit changes. A contact can be requested at any
earlier all-zero comparison. On a west contact, editing site 8
switches between emission and permanent silence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def test (x : Row) := Sentry.flip x 8

def Report (x : Row) (d : Nat) :=
  Sound.alarmBit.fires (run x d) ∧ ∀u<d,¬Sound.alarmBit.fires (run x u)

variable {x y : Row} {m n j k w p d : Nat} {b : Int}

theorem one (x : Row) :
    test x 8= !x 8 ∧ ∀i,i≠8 → test x i=x i := by
  simp [test,Sentry.flip,Tower.trial]
  intro i h
  exact fun g=>False.elim (h g)

theorem edited (h : Has x b k w) (i : Nat) :
    Has (Sentry.flip x (b+↑i)) b k (w ^^^ 2^i) := by
  intro u l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h _ l,Sentry.flip,Tower.trial]
  by_cases g : i=u
  · subst u;simp
  simp [g,show b+↑u≠b+↑i by omega]

theorem Cap.edited (h : Cap x p k w) : Cap (test x) p k (w ^^^ 0x80) := by
  refine ⟨?_,Clash.edited h.high 7⟩
  intro i
  rw [(one _).2 _ (by omega),h.low]

theorem Report.copy (a : Report x d)
    (h : ∀u≤d,∀i : Int,-3≤i → i≤0 → run y u i=run x u i) :
    Report y d := by
  have e (u : Nat) (l : u≤d) :
      Sound.alarmBit.fires (run y u) ↔ Sound.alarmBit.fires (run x u) := by
    rw [Sound.alarmBit_iff,Sound.alarmBit_iff,Sound.face,Sound.face,
      h u l _ (by decide) (by decide),h u l _ (by decide) (by decide),
      h u l _ (by decide) (by decide),h u l _ (by decide) (by decide)]
  exact ⟨(e _ (by omega)).mpr a.1,fun u l=>mt (e u (by omega)).mp (a.2 u l)⟩

theorem deliver (s : trace x 0 p d) (u : Has (run x d) 1 1 1)
    (v : (p+d)%13=11) : Report x (d+1) := by
  have q := Stride.Audit.lit s u v
  refine ⟨(Sound.alarmBit_iff _).mpr (Sound.disturbed s.2 ((atZero _).mpr q.1) v),?_⟩
  intro i l
  by_cases g : i=d
  · subst i;exact Sound.silent s.2
  exact Sound.silent (s.1 i (by omega)).1

theorem hold (s : trace x 0 p d) (a : Locked (run x d) 0 (p+d)) :
    ¬Sound.alarmBit.eventually x := by
  rintro ⟨t,v⟩
  by_cases l : t<d
  · exact Sound.silent (s.1 t l).1 v
  rw [show t=d+(t-d) by omega,run_add] at v
  exact Sound.silent (Stride.lockMore (u:=p+d+(t-d)) a (t-d) rfl).1 v

theorem blockWest (l : m<n) : ¬Sound.alarmBit.eventually (test (run (row m n) (date m))) := by
  have a := western (Nat.le_of_lt l)
  rw [decide_eq_false (Nat.ne_of_lt l)] at a
  obtain ⟨g,u⟩ := a.edited.step (d:=11) (q:=2) (z:=0x03c) (by decide) (by decide +kernel)
  exact hold g ⟨u.low,0x03c,by decide,u.high⟩

theorem admitTie (m : Nat) : Report (test (run (row m m) (date m))) 14 := by
  have a := western (Nat.le_refl m)
  rw [decide_eq_true rfl] at a
  obtain ⟨g,u⟩ := a.edited.step (d:=1) (q:=13) (z:=1) (by decide) (by decide +kernel)
  exact deliver g u.high (by decide)

theorem change (l : m≤n) :
    Sound.alarmBit.eventually (test (run (row m n) (date m))) ↔
    ¬Sound.alarmBit.eventually (row m n) := by
  rw [exact]
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · exact iff_of_true ⟨_,(admitTie m).1⟩ (fun f=>f rfl)
  exact iff_of_false (blockWest g) (fun f=>f (Nat.ne_of_lt g))

private theorem prepared (l : j<n) : Cap (run (Meet.east n) (date j)) 11 27 0x6e22f16 := by
  have a := ordinary l (s:=103) (by decide)
  rw [show 129+1677*j+103=date j by unfold date;omega] at a
  have b : Has (run Compare.base (date j)) (lane 0+1) 27 0x6e22f16 := by
    apply Meet.standard _ _ (by decide)
    simp only [ground,field,show (date j+12)%13=10 by unfold date;omega]
    decide +kernel
  refine ⟨(Meet.steady (n:=n) (t:=date j) (by unfold date Meet.contact;omega)).phase
    (by unfold date;omega),?_⟩
  intro i hi
  rw [a _ (by omega)]
  exact b _ hi

theorem admit (l : j<m) (r : j<n) : Report (test (run (row m n) (date j))) 27 := by
  obtain ⟨g,h⟩ := (prepared r).edited.step (d:=1) (q:=26) (z:=1) (by decide) (by decide +kernel)
  have f := flight m n (date j)
  have a : Rightmost (test (run (row m n) (date j))) (test (run (Meet.east n) (date j)))
      (pin m+↑(date j)) := by
    refine ⟨?_,?_⟩
    · rw [(one _).2 _ (by unfold pin date;omega),(one _).2 _ (by unfold pin date;omega)]
      exact f.1
    intro i hi
    by_cases b : i=8
    · rw [b,(one _).1,(one _).1,f.2 _ (by unfold pin date;omega)]
    rw [(one _).2 _ b,(one _).2 _ b,f.2 i hi]
  apply (deliver g h.high (by decide)).copy
  intro u v i hi _
  exact (a.after u).2 _ (by unfold pin date;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
