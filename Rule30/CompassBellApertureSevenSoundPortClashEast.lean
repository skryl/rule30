import Rule30.CompassBellApertureSevenSoundPortClash

/-! The packet brings a third flag. Three shrinking cones suffice
for the eight ticks before the fronts meet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Meet (east Approach)

def word (a : Bool) := if a then 0xd84b96 else 0xe22f16

variable {j n m z k t s : Nat}

theorem ordinary (h : j<n) (g : s<129) :
    West (run (east n) (129+1677*j+s)) (run Compare.base (129+1677*j+s)) 533 := by
  have a := Meet.incoming (Nat.le_of_lt h) s
  have e := a.lower (p:=129+1677*j+s) g (by omega)
  have u : Lower (run Compare.base (129+1677*j+s)) (lane (n-j)) (129+1677*j+s) :=
    Sound.Port.restored (n-j) _
  intro i hi
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=lane (n-j)-↑k :=
    ⟨(lane (n-j)-i).toNat,by unfold lane;omega⟩
  rw [u,e]

private theorem near (h : j≤n) (g : s<129) (v : k≤41)
    (a : ((Canal.start::crossing)[s]?).any (fun e =>
      decide (k≤e.fixed) && e.bits%2^k==z)=true)
    (d : ∀i : Fin k,z.testBit i.val=ground (129+s+12) (40-i.val)) :
    West (run (east n) (129+1677*j+s)) (run Compare.base (129+1677*j+s)) (↑k) := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · have u := Meet.incoming (Nat.le_refl j) s
    rw [Nat.sub_self] at u
    have q : Has (run (east j) (129+1677*j+s)) (lane 0+1) k z := by
      obtain ⟨y,p,e⟩ := u
      rw [←e,show lane 0+1=lane 0+41-41+1 by omega]
      exact Prime.sample p (by omega) a
    have b : Has (run Compare.base (129+1677*j+s)) (lane 0+1) k z := by
      apply Meet.standard _ _ v
      intro i
      rw [d]
      simp only [ground,field,show (129+1677*j+s+12)%13=(129+s+12)%13 by omega]
    exact (Meet.ordinary (u.lower (p:=129+1677*j+s) g (by omega)) q b rfl).trim
      (by unfold lane;omega)
  exact (ordinary l g).trim (by omega)

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

theorem margin (h : m≤n) (l : t<date m) :
    West (run (east n) t) (run Compare.base t) (pin m+↑t+2) := by
  by_cases a : t<date m-8
  · exact (Meet.baseWest (Meet.steady (by unfold date at l;unfold Meet.contact;omega))).trim
      (by unfold pin;omega)
  unfold pin date at *
  by_cases c : t<129+1677*m+99
  · have e := near (s:=95) (k:=11) (z:=0x74a) h (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have f := e.move (t-(129+1677*m+95))
    rw [←run_add,←run_add,show 129+1677*m+95+(t-(129+1677*m+95))=t by omega] at f
    exact f.trim (by omega)
  by_cases d : t<129+1677*m+102
  · have e := near (s:=99) (k:=9) (z:=0xe7) h (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have f := e.move (t-(129+1677*m+99))
    rw [←run_add,←run_add,show 129+1677*m+99+(t-(129+1677*m+99))=t by omega] at f
    exact f.trim (by omega)
  have e := near (s:=102) (k:=8) (z:=0x74) h (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 129+1677*m+102=t by omega] at e
  exact e.trim (by omega)

theorem frame (h : j≤n) : Has (run (east n) (date j)) 1 24 (word (decide (j=n))) := by
  rw [show date j=129+1677*j+103 by unfold date;omega]
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · obtain ⟨y,p,e⟩ := Meet.incoming (Nat.le_refl j) 103
    rw [←e,Nat.sub_self] at *
    have z := Prime.sample (i:=103) (m:=24) (w:=0xd84b96) p (by decide) (by decide +kernel)
    rw [decide_eq_true rfl]
    exact z
  have b : Has (run Compare.base (129+1677*j+103)) (lane 0+1) 24 0xe22f16 := by
    apply Meet.standard _ _ (by decide)
    simp only [ground,field,show (129+1677*j+103+12)%13=10 by omega]
    decide +kernel
  have e := ordinary l (s:=103) (by decide)
  rw [decide_eq_false (Nat.ne_of_lt l)]
  intro i hi
  rw [e _ (by omega)]
  exact b i hi

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
