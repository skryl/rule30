import Rule30.TrackFlagSoloBlocks

/-! A block may be absent because the first row differs or the
opening misses this alignment. Both causes hold for the whole
block. Every delivered rectangle reaches the receiver intact. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag
open TrackFlag.Glide (P)
open TrackFlag.Slate.Registers (Buffer image fresh push)
open Single (Begins)
set_option Elab.async false
set_option maxHeartbeats 2400000

instance (p : CTS.Program) (w : Word) (e : Nat) : Decidable (good p w e) := by
  unfold good Walk.Feed.wins
  infer_instance

def send (p : CTS.Program) (w : Word) (e : Nat) (s : Buffer p) :=
  if good p w e then push s (Slate.signal e) else (s,false)

def memory (p : CTS.Program) (w : Word) : Nat → Buffer p
  | 0 => fresh p
  | e+1 => (send p w e (memory p w e)).1

def alarm (p : CTS.Program) (w : Word) (e : Nat) :=
  (send p w e (memory p w e)).2

variable {p : CTS.Program} {a i e : Nat} {w : Word}

theorem confirmed (h : alarm p w e=true) : good p w e := by
  by_cases f : good p w e
  · exact f
  simp [alarm,send,f] at h

theorem live (g : Slate.block (P p) a) (h : good p w a) :
    Slate.channel (Slate.side a) (Slate.ticket a)
      (fun j => image (memory p w (a+j))) (fun j => alarm p w (a+j)) := by
  intro i l
  have r := (Slate.stable g (i:=i) l).2.2.2.2.1
  have b := (stable g l).mpr h
  dsimp only
  rw [←Nat.add_assoc,memory,alarm,send,if_pos b,r]
  exact (Slate.Registers.pushed ..).symm

theorem silent (g : Slate.block (P p) a) (h : ¬good p w a) (l : i≤Slate.width a) :
    memory p w (a+i)=memory p w a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have b : ¬good p w (a+i) := fun f => h ((stable g (by omega)).mp f)
    rw [←Nat.add_assoc,memory,send,if_neg b]
    exact ih (by omega)

theorem alignedAt (p : CTS.Program) (w : Word) (e : Nat)
    (v : Slate.enabled (P p) e → e%Slate.width e=0) :
    image (memory p w e)=Slate.ready (image (memory p w e)).core := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => rfl
    | succ e =>
      by_cases u : Slate.enabled (P p) e
      · obtain ⟨a,g,l,h⟩ := Slate.cover u
        have z : e+1=a+Slate.width a := by
          by_cases c : e+1-a<Slate.width a
          · have f := Slate.stable g c
            rw [show a+(e+1-a)=e+1 by omega] at f
            have r := v f.1
            omega
          omega
        have r := ih a (by omega) (fun _ => g.2)
        rw [z]
        by_cases b : good p w a
        · exact Slate.aligned (live g b) r (Nat.le_refl _)
        rw [silent g b (Nat.le_refl _)]
        exact r
      have z : ¬good p w e := fun f => u f.1
      rw [memory,send,if_neg z]
      exact ih e (by omega) (fun f => False.elim (u f))

theorem event (g : Slate.block (P p) a) (h : good p w a) (l : i<Slate.width a) :
    alarm p w (a+i)=true ↔
      i+1=Slate.width a ∧ Slate.accepts p (Slate.side a) (Slate.ticket a) :=
  Slate.received (live g h) (alignedAt p w a (fun _ => g.2)) (Slate.positive a) i l

theorem noFalse (h : alarm p w e=true) : Halts CTS.next CTS.halted (CTS.initial p w) := by
  have u := confirmed h
  obtain ⟨a,g,l,k⟩ := Slate.cover u.1
  have i : e-a<Slate.width a := by omega
  have c : a+(e-a)=e := by omega
  have r := (stable (w:=w) g i).mp (by rwa [c])
  have y := ((event g r i).mp (by rwa [c])).2
  exact Slate.square p w r.2.1 (Slate.tight a) y

theorem result (r : Begins p) (w : Word) (cut : Nat) :
    (∃e,cut<e ∧ alarm p w e=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨e,_,h⟩
    exact noFalse h
  intro h
  obtain ⟨a,l,g,d,z⟩ := certificate r w cut h
  have m := Slate.length a
  exact ⟨a+(Slate.width a-1),by omega,(event g d (by omega)).mpr ⟨by omega,z⟩⟩

end Rule30.TrackPairRead.Solo
