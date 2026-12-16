import Rule30.QueueVetoDecoyRank

/-! A single diagnostic at the common release date. The signal cell
is in the moving address band. Its change persists on that ray for
all later times, excluding the entire aligned command tail. -/
namespace Rule30.QueueVeto.Frontier.Uniform.Decoy
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

def trial := Trace.edit (boot w b) (signalAt w.length) (signalSite w.length)
def view (t : Nat) : Row := fun i => trial w b t (i+↑t-shift w.length)

theorem routed :
    signalAt w.length=slot w b+base w b ∧ signalSite w.length=Trace.target w b := by
  constructor
  · rw [signalAt,(schedule w b).1,Nat.add_assoc];rfl
  exact (Trace.address w b).symm

theorem signal :
    run (boot w b) (signalAt w.length) (signalSite w.length)=bit w b := by
  rw [(routed w b).1,(routed w b).2,Uniform.observe,Trace.target,
    ←Nat.add_zero (base w b),show (0:Int)= -2*↑(0:Nat) by omega,
    exposure _ _ _ (Nat.zero_le _)]
  exact Frontier.literal w b _ (Nat.zero_le _)

theorem struck (t : Nat) (l : signalAt w.length≤t) :
    Rightmost (view w b t) ((clock w b).row t) 0 := by
  have h : Rightmost (Duet.change (run (boot w b) (signalAt w.length))
      (signalSite w.length) true) (run (boot w b) (signalAt w.length)) (signalSite w.length) := by
    constructor
    · rw [Duet.change.bit]
      simp
    intro i a
    exact Duet.change.other _ _ _ (by omega)
  have p := h.after (t-signalAt w.length)
  rw [←run_add,Nat.add_sub_of_le l] at p
  have m : Rightmost (trial w b t) (run (boot w b) t) (↑t-shift w.length) := by
    rw [trial,Trace.edit,if_neg (by omega),←show signalSite w.length+
      ↑(t-signalAt w.length)=↑t-shift w.length by rw [site];omega]
    exact p
  have q (i : Int) :
      (clock w b).row t i=run (boot w b) t (i+↑t-shift w.length) := by
    rw [row,frame,boot,Copper.translate]
    congr 1
    omega
  constructor
  · rw [view,q,Int.zero_add]
    exact m.1
  intro i a
  rw [view,q]
  exact m.2 _ (by omega)

theorem noSingleton (m k : Nat) (v : Word) (l : command w.length≤k) :
    ¬parse (clock w b) m (view w b (signalAt w.length)) k v=true :=
  exclude w b (zeroAge w b) (Nat.le_refl _) (struck w b _ (Nat.le_refl _)) m k v l

theorem noEmpty (m k : Nat) (v : Word) (l : command w.length≤k) :
    ¬parse (clock w b) m (view w b (emptyAt w.length)) k v=true :=
  exclude w b (emptyAge w b) (by omega) (struck w b _ (Nat.le_of_lt (timing _).2.2.1)) m k v l

theorem future (j : Nat) (g : Valid w b j) (a : command w.length≤j)
    (m k : Nat) (v : Word) (l : command w.length≤k) :
    ¬parse (clock w b) m (view w b (instant w b j)) k v=true := by
  have p : instant w b (command w.length)≤instant w b j := by
    rcases Nat.eq_or_lt_of_le a with z|z
    · rw [z];exact Nat.le_refl _
    exact Nat.add_le_add_left (Nat.le_of_lt (Queue.Binary.earlier (Frontier.table fixed w b)
      rfl (lives w b j g) z)) _
  have z := (generatedAt w b).1
  have f := (timing w.length).1
  apply exclude w b (priced w b j g).2.1 a _ m k v l
  exact struck w b _ (by split at z <;> omega)

end Rule30.QueueVeto.Frontier.Uniform.Decoy
