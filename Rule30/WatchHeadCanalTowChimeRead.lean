import Rule30.WatchHeadCanalTowChimePlate

/-! The three highs at offsets 0, 1 and 11 certify the very
first clock difference without any phase input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
namespace Chime
open Quick.Seven.Library
set_option maxRecDepth 12000

def trip (f : Nat → Bool) (s : Nat) :=
  f s=true ∧ f (s+1)=true ∧ f (s+11)=true

def window (t n : Nat) := t+155+(65*(hops t n-1)+28)

theorem completion (t n : Nat) :
    window t n+11=t+delay t n ∧ t+delay t n+26=arrives t n := by
  have p := (length t n).1
  unfold window delay arrives
  omega

private theorem silent : ∀t : Fin 137,¬trip beat t.val := by unfold trip;decide +kernel

theorem noTrip (s : Nat) : ¬trip beat s := by
  have q (r : Nat) : beat (s+r)=beat (s%137+r) := by
    unfold beat Steer.wall Steer.base
    congr 2
    omega
  intro h
  apply silent ⟨s%137,by omega⟩
  have e : beat s=beat (s%137) := q 0
  exact ⟨e.symm.trans h.1,(q 1).symm.trans h.2.1,(q 11).symm.trans h.2.2⟩

theorem opening (t n : Nat) :
    beat (window t n)=true ∧ beat (window t n+1)=true := by
  have q := (length t n).2.2
  unfold port at q
  have d := (length t n).1
  have v : Steer.wall (19+25*28) 0=true ∧ Steer.wall (19+25*29) 0=true := by decide +kernel
  unfold beat window Steer.wall Steer.base at *
  rw [show (0-25*↑(t+155+(65*(hops t n-1)+28):Nat):Int)%137=(0-(19+25*28))%137 by omega,
    show (0-25*↑(t+155+(65*(hops t n-1)+28)+1:Nat):Int)%137=(0-(19+25*29))%137 by omega]
  exact v

def First (f : Nat → Bool) (t n : Nat) :=
  (∀s<t+delay t n, f s=beat s) ∧
  f (t+delay t n)=true ∧ beat (t+delay t n)=false ∧
  trip f (window t n) ∧ ∀s<window t n, ¬trip f s

def Verdict (f : Nat → Bool) (t n : Nat) (a b : Bool) :=
  if a || b then f=beat else First f t n

theorem detect {f : Nat → Bool} {t n : Nat} {a b : Bool}
    (h : Verdict f t n a b) : (∃s,trip f s) ↔ a=false ∧ b=false := by
  rw [Verdict] at h
  split at h
  · rename_i p
    rw [h]
    exact iff_of_false (fun ⟨s,z⟩ => noTrip s z)
      (by rintro ⟨rfl,rfl⟩;contradiction)
  rename_i p
  exact iff_of_true ⟨_,h.2.2.2.1⟩ (by cases a <;> cases b <;> simp_all)

theorem verdict {t n : Nat} {a b : Bool} {y : Nat → Row} (h : Ready (y t) (port t n) a b)
    (quiet : ∀u<t,y u 0=beat u)
    (future : ∀r, y (t+r)=run (y t) r) :
    Verdict (fun s => y s 0) t n a b := by
  have eq (s : Nat) (l : (a || b)=true ∨ s<t+delay t n) : y s 0=beat s := by
    by_cases g : s<t
    · exact quiet s g
    rw [show s=t+(s-t) by omega,future]
    exact before h _ (l.imp_right (by omega))
  rw [Verdict]
  split
  · rename_i p
    exact funext (fun s => eq s (.inl p))
  rename_i p
  obtain ⟨rfl,rfl⟩ : a=false ∧ b=false := by cases a <;> cases b <;> simp_all
  have v := (completion t n).1
  have g := opening t n
  have f := fire h
  have z : y (t+delay t n) 0=true := by rw [future,f.1]
  refine ⟨fun s l => eq s (.inr l),z,f.2,?_,?_⟩
  · exact ⟨(eq _ (.inr (by omega))).trans g.1,(eq _ (.inr (by omega))).trans g.2,
      by rw [v];exact z⟩
  intro r l p
  apply noTrip r
  exact ⟨(eq _ (.inr (by omega))).symm.trans p.1,
    (eq _ (.inr (by omega))).symm.trans p.2.1,(eq _ (.inr (by omega))).symm.trans p.2.2⟩

end Chime
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
