import Rule30.TrackQuorumDuet

/-! Strobe phase chosen by a shift using the hypothetical seed.
On the actual orbit, the eastern test excludes every later seed.
The signed displacement in the western test checks the finite
deletion equation while excluding every earlier seed. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open TrackPairRead (written fits)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

variable {p : CTS.Program}

def delta (p : CTS.Program) (w h : Word) : Int :=
  (body w+2^(3*w.length)*body (written p h) : Nat) - (body h : Int)

theorem exact (p : CTS.Program) (w h : Word) :
    delta p w h=0 ↔ fits (CTS.initial p w) h := by
  rw [delta,←Queue.append]
  change _ ↔ h=w++written p h
  constructor
  · intro e
    exact TrackPairRead.digit _ _ (by omega)
  intro e
  conv => lhs;rhs;rw [e]
  omega

def delay (w : Word) (k : Nat) := 2^(k+1)-Queue.launch 0 w%2^(k+1)+2^k

theorem range (w : Word) (k : Nat) : delay w k<2^(k+2) := by
  rw [delay,Nat.pow_succ 2 (k+1),Nat.pow_succ]
  have := Nat.two_pow_pos k
  omega

theorem normalization (w : Word) (k b : Nat) (a : 2^(k+1) ∣ b) :
    ∃m, Queue.launch 0 w+(b+delay w k)=2^k*(2*m+1) := by
  obtain ⟨m,rfl⟩ := a
  let s := Queue.launch 0 w
  have t := Nat.mod_add_div s (2^(k+1))
  have g := Nat.mod_lt s (Nat.two_pow_pos (k+1))
  refine ⟨m+1+s/2^(k+1),?_⟩
  rw [Nat.mul_add (2^k) _ 1,←Nat.mul_assoc,←Nat.pow_succ,Nat.mul_one,
    Nat.mul_add (2^(k+1)),Nat.mul_succ,delay]
  unfold s at *
  omega

theorem normalized (p : CTS.Program) (w : Word) (k b : Nat) (a : 2^(k+1) ∣ b) :
    (panel p).after (row p w) (b+delay w k) ((panel p).tap k)=true := by
  obtain ⟨m,h⟩ := normalization w k b a
  rw [row,Queue.encoded,Queue.install,Queue.Panel.deck,(panel p).clock,h,(panel p).active]
  exact decide_eq_true (by omega)

variable (f : Family p)

def atEast (i t : Nat) := (panel p).tap (f.rank i)+t

theorem selector (i j b u : Nat) (h : Word) (a : 2^(f.rank i+1) ∣ b) :
    let t := (panel p).P*(b+delay (f.tape i) (f.rank i))
    run (row p (f.tape j)) u (westSite p (f.tape i) (delta p (f.tape i) h) u)=true ∧
      run (row p (f.tape j)) t (atEast f i t)=true ↔
        i=j ∧ fits (CTS.initial p (f.tape j)) h := by
  dsimp only
  have e := normalized p (f.tape i) (f.rank i) b a
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · constructor
    · rintro ⟨_,r⟩
      exact False.elim ((Ruler.front (f.apart i j l) _).1 (e.trans r.symm))
    rintro ⟨x,_⟩;omega
  · rw [edge p _ _ _ _ (Int.le_refl _),exact]
    exact ⟨fun g => ⟨rfl,g.1.2⟩,fun g => ⟨⟨rfl,g.2⟩,e⟩⟩
  have z := ordered p _ _ (f.length _ _ l)
  rw [edge _ _ _ _ _ (Int.le_of_lt z)]
  constructor
  · rintro ⟨⟨x,_⟩,_⟩;omega
  rintro ⟨x,_⟩;omega

end Rule30.TrackQuorum.Duet
