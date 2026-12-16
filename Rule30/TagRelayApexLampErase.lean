import Rule30.TagRelayApexLampRead

/-! One erased high at the receiving pin, witnessed on the delayed
orbit. The altered row determines the whole future by ordinary Rule 30. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Line
open Retry (miss high)
open Recurrent (toggle)
set_option Elab.async false

def arrival (d n : Nat) := d+Live.erasedAt n
def drop (z : Nat → Row) (d n : Nat) := toggle (z (arrival d n)) 42512

variable {r z : Nat → Row} {d w n t : Nat}

theorem Sender.high (s : Sender r true) (n : Nat) :
    r (Live.erasedAt n) 42512=true := by
  have a := s.payload n
  rw [Retry.block,if_pos rfl,Retry.flag,Prod.mk.injEq,Prod.mk.injEq] at a
  have v := a.2.1
  rw [pin,Nat.zero_add] at v
  exact v

theorem Link.real (g : Link r z d w) (s : Sender r true) (p : Live.erasedAt n≤w) :
    r (Live.erasedAt n) 42512=true ∧ z (arrival d n) 42512=true ∧
      drop z d n 42512=false ∧ ∀j,drop z d n j≠z (arrival d n) j ↔ j=42512 := by
  have a : z (arrival d n) 42512=r (Live.erasedAt n) 42512 := by
    have v := g.channel s (high n) p
    rw [pin,pin,Nat.zero_add] at v
    exact v
  rw [s.high] at a
  exact ⟨s.high _,a,by rw [drop,toggle,if_pos rfl,a];rfl,fun j => Recurrent.toggle_one _ _ _⟩

theorem Link.earlier (g : Link r z d w) (n t : Nat) (l : t<arrival d n) :
    feed z d (miss n) t=z t := by
  by_cases a : t<d+662650
  · rw [feed,if_pos a]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [feed_at,g.live]
  unfold arrival Live.erasedAt at l
  clear a
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,←ih (by omega)]
    funext k
    apply Classical.byContradiction
    intro v
    obtain ⟨m,p,_,q⟩ := (transition _ _ _ _).mp v
    rw [Retry.miss,if_neg (by intro z;rw [z] at p;omega)] at q
    contradiction

theorem Link.erased (g : Link r z d w) (s : Sender r true) (p : Live.erasedAt n≤w) :
    trace (z (d+662650)) (miss n) (Retry.tick (high n))=drop z d n := by
  have f : z (arrival d n)=run (z (d+662650)) (Retry.tick (high n)) := by
    rw [arrival,Live.erasedAt,←Nat.add_assoc,g.live]
  unfold Retry.tick at f
  rw [←Nat.add_zero (Retry.tick (high n)),suffix _ _ _ _ (by decide),run,
      Retry.earlier _ _ _ (Nat.le_refl _),show miss n (high n)=some false from if_pos rfl,
      Serial.applyAt,Option.getD_some,write,←run_add,←f]
  funext j
  rw [replace,drop,toggle]
  by_cases q : j=42512
  · subst j
    rw [if_pos rfl,if_pos rfl,(g.real s p).2.1]
    rfl
  rw [if_neg q,if_neg q]

theorem Link.after (g : Link r z d w) (s : Sender r true) (p : Live.erasedAt n≤w) (t : Nat) :
    feed z d (miss n) (arrival d n+t)=run (drop z d n) t := by
  rw [arrival,Live.erasedAt,←Nat.add_assoc d 662650,Nat.add_assoc (d+662650),
      feed_at,Lamp.later _ _ _ _ t,g.erased s p]
  intro j a
  exact if_neg (by intro z;rw [z] at a;omega)

theorem Link.one_loss (g : Link r z d w) (s : Sender r true) (n : Nat)
    (dense : Bool) (t : Nat) (h : t-d+147852≤w) :
    test (feed z d (miss n)) dense t ↔ ∃k,t=d+Live.showAt k ∧ k≠n := by
  rw [g.accepts s (Live.miss_erasures n) _ _ h,Live.miss_opening]
  simp only [true_and]
  apply exists_congr
  intro k
  unfold Retry.miss Retry.high
  split <;> split <;> simp <;> omega

theorem Link.recovered (g : Link r z d w) (s : Sender r true) (n : Nat)
    (dense : Bool) (t : Nat) (h : Live.erasedAt n+t+147852≤w) :
    Beacon.Long.test Beacon.Long.count dense (drop z d n) t ↔ ∃k,t=3897750+2709795*k := by
  rw [←Lamp.ordinary,←shift (g.after s (n:=n) (by omega)),
    g.one_loss s _ _ _ (by unfold arrival;omega)]
  constructor
  · rintro ⟨k,a,l⟩
    rw [arrival,Live.time,Live.formula] at a
    exact ⟨k-n-1,by omega⟩
  rintro ⟨k,rfl⟩
  exact ⟨n+1+k,by rw [arrival,Live.time,Live.formula];omega,by omega⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Line
