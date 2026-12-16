import Rule30.TrackChimeSnapMask

/-! No installation decision is stored. Passing pulses pass
immediately. An expiring pulse that passes the mask waits in a
single bit until the next activation. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line cursor)
open Divider (Wire)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

def send (u : Nat) (f : Wire) (n : Nat) :=
  let a := label p w n u
  (Sieve.lamp p w n u).expired && mask (app p (mode p a) (decode p a)) f n

def passthrough (u : Nat) (f : Wire) (n : Nat) :=
  f n && !(Sieve.lamp p w n u).expired

def output (u : Nat) (f : Wire) (n : Nat) :=
  passthrough p w u f n ||
    Divider.delay (Sieve.stream p w u) (send p w u f) 1 n

def ring (u : Nat) (f : Wire) (n : Nat) :=
  f n && (Sieve.lamp p w n u).expired && (decode p (label p w n u)).isNone

theorem dark (h : Wire) (t : Nat) : Divider.delay h (fun _ => false) 1 t=false := by
  apply Bool.eq_false_iff.mpr
  intro y
  rw [Divider.shifted h (fun _ => false) 1 t (by simp)] at y
  simp at y

variable {p : CTS.Program} {w : Word} {f : Wire} {i u : Nat}

theorem transparent (h : Good p w i f) (l : u<seat p w i) :
    output p w u f=f ∧ ∀n,ring p w u f n=false := by
  have e : send p w u f=fun _ => false := by
    funext t
    cases z : f t with
    | false => simp [send,maskLow _ _ _ z]
    | true => simp [send,before h l z]
  constructor
  · funext n
    rw [output,e,dark]
    cases z : f n with
    | false => simp [passthrough,z]
    | true => simp [passthrough,z,before h l z]
  intro n
  cases z : f n with
  | false => simp [ring,z]
  | true => simp [ring,before h l z]

theorem writer (h : Good p w i f) (v : line p w i≠[]) :
    Good p w (i+1) (output p w (seat p w i) f) ∧
      ∀n,ring p w (seat p w i) f n=false := by
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil v
  let a := app p (cursor p i) (some b)
  have t (n : Nat) (z : f n=true) :
      (Sieve.lamp p w n (seat p w i)).expired=true ∧
      mode p (label p w n (seat p w i))=cursor p i ∧
      decode p (label p w n (seat p w i))=some b := by
    obtain ⟨d,l,r⟩ := recurring h v z
    rw [e] at r
    exact ⟨(d _).mpr rfl,l,r⟩
  have g : send p w (seat p w i) f=mask a f := by
    funext n
    cases z : f n with
    | false => simp [send,maskLow _ _ _ z]
    | true =>
      obtain ⟨q,r,s⟩ := t n z
      simp [send,q,r,s,a]
  have d : output p w (seat p w i) f=
      Divider.delay (Sieve.stream p w (seat p w i)) (mask a f) 1 := by
    funext n
    rw [output,g,passthrough]
    cases z : f n with
    | false => simp
    | true => simp [(t n z).1]
  refine ⟨by rw [d];exact relay _ _ _ _ _ e h,?_⟩
  intro n
  cases z : f n with
  | false => simp [ring,z]
  | true => simp [ring,(t n z).2.2]

theorem terminal (h : Good p w i f) (v : line p w i=[]) (k : Nat) :
    ring p w (seat p w i) f (date p w i+2*k*Divider.span p w i)=true := by
  let t := date p w i+2*k*Divider.span p w i
  have g : f t=true := (h.2 t).mpr ⟨2*k,rfl⟩
  obtain ⟨d,_,r⟩ := incident p w i (2*k) (fun _ => by omega)
  rw [v] at r
  rw [ring,g,(d _).mpr rfl,r]
  rfl

end Rule30.TrackChime.Snap
