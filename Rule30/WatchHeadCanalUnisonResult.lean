import Rule30.WatchHeadCanalUnisonBobbin

/-! Exact moving readout for Bobbin's X/Y input family, including
every empty launch after exhaustion. The positions move and these
observations are conditional on the canonical launch dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open Fast (Clock)
set_option maxRecDepth 5000

variable (u : Word)

def tape (k : Nat) := tapeAt bobbin (input u) k
def report (x : Row) (k : Nat) := pair bobbin (input u) origin x k
def instant (k : Nat) := tick bobbin (input u) origin k

private theorem replace (p : CTS.Program) (w : Word) (q r : Clock) (k : Nat)
    (d : r.P=q.P) (t : ∀i,r.tap i=q.tap i) (x : Row) :
    pair p w q x k ↔ pair p w r x k := by
  simp only [pair,east,west,tick,d,t]

theorem finiteTime (n k : Nat) (l : 3*k+1<n) :
    report u (board (input u) n).x k ↔ tape u k=[] := by
  exact (replace bobbin (input u) origin (finite origin n) k rfl
    (Flare.Focus.location _ _) _).trans
    (exactPair _ _ _ (ready origin l))

theorem all (k : Nat) : report u (full (input u)).x k ↔ tape u k=[] := by
  exact (replace bobbin (input u) origin (limit origin) k rfl (limitTap origin) _).trans
    (exactPair _ _ _ (constant origin k))

theorem copies {k : Nat} (g : tape u k=[]) (n : Nat) :
    report u (full (input u)).x (k+n) ∧
    Queue.launch 0 (input u)+elapsed bobbin (input u) (k+n)=2^(3*(k+n)) := by
  have v := recurrent bobbin (input u) g n
  exact ⟨(all u _).mpr v.1,(absolute ..).trans v.2⟩

theorem late {k : Nat} (g : tape u k=[]) (t : Nat) :
    ∃r,t<instant u r ∧ report u (full (input u)).x r := by
  have h (r : Nat) : r≤instant u r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have a : instant u r<instant u (r+1) := chronological ..
      omega
  exact ⟨k+(t+1),Nat.lt_of_lt_of_le (by omega) (h _),(copies u g _).1⟩

theorem fifo :
    report u (full (input u)).x (10*u.length+1) ↔
      ForwardLoom.Bobbin.Fifo.printed u=[] := by
  rw [all,tape,show tapeAt bobbin (input u) (10*u.length+1)=
    ForwardLoom.Bobbin.Fifo.printed u from ForwardLoom.Bobbin.Fifo.printedAt u]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
