import Rule30.TrackChimeSlateTone

/-! A raw face, a flag bearing one residue, a pulse, and the last
expiry decision suffice to operate the one-slot writer. -/
namespace Rule30.TrackChime.Slate
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire)
open Sieve (lamp)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def select (j : Nat) (f : Wire) (n : Nat) :=
  let a := tone p w n j
  out p w n j && Snap.mask (Snap.app p (Snap.mode p a) (Snap.decode p a)) f n

def output (j : Nat) (f : Wire) (n : Nat) :=
  (f n && !out p w n j) || Divider.delay (beat p w j) (select p w j f) 1 n

def alarm (j : Nat) (f : Wire) (n : Nat) :=
  f n && out p w n j && (Snap.decode p (tone p w n j)).isNone

def Aligned (f : Wire) := ∀n,f n=true → start p w n=true

theorem signal (j : Nat) (f : Wire) (h : Aligned p w f) (n : Nat) (x : f n=true) :
    out p w n j=(lamp p w n (origin p w+j)).expired := by
  rw [sensing,h _ x,Bool.true_and]

theorem enabled (j : Nat) (f : Wire) (h : Aligned p w f) :
    select p w j f=Snap.send p w (origin p w+j) f := by
  funext n
  cases e : f n with
  | false => simp [select,Snap.send,Snap.maskLow _ _ _ e]
  | true =>
    have r := signal p w j f h n e
    cases y : out p w n j with
    | false => simp [select,Snap.send,←r,y]
    | true => simp [select,Snap.send,←r,y,translated _ _ _ _ y]

theorem notified (j : Nat) (f : Wire) (h : Aligned p w f) :
    alarm p w j f=Snap.ring p w (origin p w+j) f := by
  funext n
  cases e : f n with
  | false => simp [alarm,Snap.ring,e]
  | true =>
    have r := signal p w j f h n e
    cases y : out p w n j with
    | false => simp [alarm,Snap.ring,←r,y]
    | true => simp [alarm,Snap.ring,←r,y,translated _ _ _ _ y]

theorem period (j n : Nat) (e : out p w n j=true) :
    beat p w j=Sieve.stream p w (origin p w+j) := by
  obtain ⟨k,g,_⟩ := fired p w n j e
  funext m
  apply Bool.eq_iff_iff.mpr
  rw [frequency g,g.2]
  exact (Sieve.launches (Sieve.unit p w)).symm

theorem forwarded (j : Nat) (f : Wire) (h : Aligned p w f) :
    output p w j f=Snap.output p w (origin p w+j) f := by
  have g : Divider.delay (beat p w j) (select p w j f) 1=
      Divider.delay (Sieve.stream p w (origin p w+j)) (Snap.send p w (origin p w+j) f) 1 := by
    rw [←enabled p w j f h]
    by_cases r : ∃n,out p w n j=true
    · obtain ⟨n,e⟩ := r;rw [period p w j n e]
    have e : select p w j f=fun _ => false := by
      funext n
      simp [select,Bool.eq_false_iff.mpr (show out p w n j≠true from fun z => r ⟨_,z⟩)]
    funext n
    rw [e,Snap.dark,Snap.dark]
  funext n
  rw [output,Snap.output,g,Snap.passthrough]
  cases e : f n with
  | false => simp
  | true => rw [signal _ _ _ _ h _ e]

theorem preserved (j : Nat) (f : Wire) (h : Aligned p w f) :
    Aligned p w (output p w j f) := by
  intro n v
  rw [output,Bool.or_eq_true] at v
  rcases v with a|a
  · exact h n ((Bool.and_eq_true _ _).mp a).1
  have g : beat p w j n=true := ((Bool.and_eq_true _ _).mp a).1
  rw [beat,running,Bool.and_eq_true] at g
  exact g.1

def wire : Nat → Wire
  | 0 => Snap.feed p w
  | j+1 => output p w j (wire j)

def fire (j n : Nat) := alarm p w j (wire p w j) n

theorem synchronized (j : Nat) :
    Aligned p w (wire p w j) ∧ wire p w j=Snap.wire p w j := by
  induction j with
  | zero =>
    refine ⟨fun n a => ?_,rfl⟩
    obtain ⟨k,h⟩ := ((Snap.seeded p w).2 n).mp a
    rw [start,decide_eq_true_eq,h,Snap.date,Snap.beginTime,Divider.span,Drum.tail,Sieve.scale]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _)
  | succ j ih =>
    rw [wire,Snap.wire]
    exact ⟨preserved _ _ _ _ ih.1,by rw [forwarded _ _ _ _ ih.1,ih.2]⟩

theorem same (j n : Nat) : fire p w j n=Snap.fire p w j n := by
  obtain ⟨h,e⟩ := synchronized p w j
  rw [fire,Snap.fire,notified _ _ _ _ h,e]

end Rule30.TrackChime.Slate
