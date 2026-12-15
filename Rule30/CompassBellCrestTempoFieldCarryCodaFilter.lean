import Rule30.CompassBellCrestTempoFieldCarryCodaReach

/-! The two primer bits 303 ticks apart are opposite in every live turn.
On the period-101 stock they agree forever. One extra sample gates Ping. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)


def active (r : Nat → Row) (t : Nat) :=
  Ping.atSite r (t-793)≠Ping.atSite r (t-1096)

def sound (r : Nat → Row) (t : Nat) := Ping.test r 1 t ∧ active r t
def reports (r : Nat → Row) (t : Nat) := Duet.alarm r t ∧ active r t

def Tracks (r q : Nat → Row) (n : Nat) :=
  (∀t,t≤reach n → Ping.atSite r t=Ping.atSite q t) ∧
    ∀t,reach n<t → ¬active r t

variable {m : Menu} {n k j t : Nat} {r q : Nat → Row} {x : Row} {a : Bool}

theorem reads (h : Choral.Loaded m 0 x) (k : Nat) :
    Ping.atSite (run x) (pulse k-1096)=m k := by
  rw [Ping.atSite,show pulse k-1096=period*k+(7514+618) by unfold pulse;omega,run_add]
  rw [show run x (period*k)=Recur.gate x k by rfl,Echo.primer (h.live k).1 (by decide)]
  cases m k <;> decide +kernel

theorem openAt (h : Choral.Loaded m 0 x) (k : Nat) : active (run x) (pulse k) := by
  rw [active,Ping.input h,reads h]
  cases m k <;> decide

theorem off (s : ∀i,Ping.atSite r (Recur.anchor n+i)=Oak.wave a i)
    (l : reach n<t) : ¬active r t := by
  have e := s (t-793-Recur.anchor n)
  have d := s (t-1096-Recur.anchor n)
  unfold reach at l
  intro g
  apply g
  rw [←Nat.add_sub_of_le (show Recur.anchor n≤t-793 by omega),
    ←Nat.add_sub_of_le (show Recur.anchor n≤t-1096 by omega),e,d,
    Oak.wave,if_neg (by omega),Oak.wave,if_neg (by omega),stock,stock]
  exact bit.same (by omega)

theorem tracks (m : Menu) (n : Nat) :
    Tracks (run (start m n)) (run (Choral.initial m false)) n :=
  ⟨fun _ l => column _ l,fun _ l => off (endPoint m n).wave l⟩

theorem Tracks.events (h : Tracks r q n) (t : Nat) :
    reports r t ↔ t≤reach n ∧ reports q t := by
  by_cases l : t≤reach n
  · rw [and_iff_right l]
    simp only [reports,Duet.alarm,Ping.changed,active,h.1 t l,h.1 _ (show t-period*4-793≤reach n by omega),
      h.1 _ (show t-period*3-793≤reach n by omega),h.1 _ (show t-period*2-793≤reach n by omega),
      h.1 _ (show t-period*2≤reach n by omega),h.1 _ (show t-793≤reach n by omega),
      h.1 _ (show t-1096≤reach n by omega)]
  simp [l,reports,h.2 t (by omega)]

theorem Tracks.pings (h : Tracks r q n) (t : Nat) :
    sound r t ↔ t≤reach n ∧ sound q t := by
  by_cases l : t≤reach n
  · rw [and_iff_right l]
    simp only [sound,Ping.test,active,h.1 t l,h.1 _ (show t-793≤reach n by omega),
      h.1 _ (show t-793-period*1≤reach n by omega),h.1 _ (show t-period*(1+1)≤reach n by omega),
      h.1 _ (show t-1096≤reach n by omega)]
  simp [l,sound,h.2 t (by omega)]

theorem compact (m : Menu) (n t : Nat) :
    sound (run (start m n)) t ↔ t≤reach n ∧ Ping.test (run (Choral.initial m false)) 1 t := by
  rw [(tracks m n).pings,sound]
  refine and_congr_right (fun _ => and_iff_left_of_imp ?_)
  intro p
  have h := (Choral.activated m false).1
  obtain ⟨k,_,rfl⟩ := Ping.phase h p
  exact openAt h k

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
