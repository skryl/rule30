import Rule30.CompassBellCrestTempoFieldCarryChoralFront

/-! A fixed column repeats from tick zero on the quiet orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Two.Feedback.Five
open Peal (Start deck atTurn alert)
def programRow (w : Word) := seed (deck w)
def quiet := seed []
def sample (x : Row) (t : Nat) := run x t probe
def regular (x : Row) := ∀i,sample x (i+447663)=sample x i
def lost (x : Row) (t : Nat) := 447663≤t ∧ sample x t≠sample x (t-447663)
def firstLoss (x : Row) (t : Nat) := lost x t ∧ ∀i<t,¬lost x i

def onset (n : Nat) := 447663*n+754821
def contact (n : Nat) := 447663*n+754720

variable {w : Word} {x : Row} {n i t : Nat}

theorem cycle (i : Nat) : Chime.menu [] (i+3)=Chime.menu [] i :=
  Chime.periodMenu [] i (by simp)

theorem reset : Loaded (Chime.menu []) 0 (run quiet 447663) ∧
    run quiet 447663 0=false := by
  have g := (loaded []).1.live 3
  rw [(loaded []).2] at g
  have r : ground (Chime.menu []) 3=ground (Chime.menu []) 0 :=
    Guarded.repeated (p:=stream (Chime.menu [])) (k:=3) (i:=0)
      (fun j _ => congrArg turn (cycle j))
  rw [Loaded,r] at g
  exact ⟨g.1,g.2.trans rfl⟩

theorem cadence : regular quiet := by
  intro i
  change run quiet _ probe=run quiet _ probe
  rw [Nat.add_comm,run_add]
  exact equal reset.1 (loaded []).1 (reset.2.trans (loaded []).2.symm) i

theorem regular.safe (h : regular x) (t : Nat) : ¬lost x t := by
  rintro ⟨g,r⟩
  exact r (by rw [←h (t-447663),Nat.sub_add_cancel g])

theorem beat (f : FirstAt x quiet probe t) (g : 447663≤t) : firstLoss x t := by
  constructor
  · have r := cadence (t-447663)
    rw [Nat.sub_add_cancel g] at r
    exact ⟨g,fun e => f.different ((e.trans (f.before _ (by omega))).trans r.symm)⟩
  intro i l
  rintro ⟨h,v⟩
  apply v
  have r := cadence (i-447663)
  rw [Nat.sub_add_cancel h] at r
  exact (f.before _ l).trans (r.trans (f.before _ (by omega)).symm)

theorem unique (h : firstLoss x t) (g : firstLoss x i) : t=i := by
  rcases Nat.lt_trichotomy t i with l|l|l
  · exact False.elim (g.2 _ l h.1)
  · exact l
  exact False.elim (h.2 _ l g.1)


theorem constant (h : ¬∃n,Start w n) : programRow w=quiet := by
  have e : Chime.menu (deck w)=Chime.menu [] := by
    funext i
    apply Classical.byContradiction
    intro f
    obtain ⟨k,_,p⟩ := Peal.locate f
    have m : ∀n : Nat,∀j<n,w[j]?≠some true := by
      intro n
      induction n with
      | zero => intro j l;omega
      | succ n ih =>
        intro j l q
        by_cases s : j<n
        · exact ih j s q
        rw [show j=n by omega] at q
        exact h ⟨n,q,ih⟩
    exact m (k+1) k (by omega) p
  rw [programRow,quiet,seed,seed,e]


end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
