import Rule30.WatchHeadCanalLayersSource

/-! The cutoff for all added generations is one rank difference.
The same row performs the actual moves in each generation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
open Compass.Pulse (Word)

def ticks (w : Word) :=
  2^(3*prior w)*(launch 0 (read w)+Scan.ticks prog (read w))-launch 0 w

def slot (n : Nat) (w : Word) : Slot := ⟨Queue.data prog,3*count w,ticks w,n⟩
def code (n : Nat) := encode (slot n)
def reader (n : Nat) (w : Word) := (slot n w).clock w

theorem installed (n : Nat) (w : Word) : (code n).row w=(slot n w).row w := placed _ _
theorem table (n : Nat) (w : Word) : (reader n w).Enabled prog :=
  (slot n w).enabled prog rfl w

theorem depth (d : Nat) (w : Word) :
    (stack d (tape w)).length≤count (stack d (tape w)) := by
  have q := (accounting d (tape w)).1
  rw [countSource,Parity.count]
  omega

theorem sufficient (d : Nat) (w : Word) : 4≤3*count (stack d (tape w)) := by
  have t := long d w
  omega

theorem bound (d : Nat) (w : Word) (v : Word) :
    launch 0 (stack d (tape w))≤launch (3*count (stack d (tape w))) v := by
  apply Nat.le_trans (Queue.range 0 _).2
  rw [formula]
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  apply Nat.pow_le_pow_right (by decide)
  have g := depth d w
  unfold limit
  omega

theorem timed (d : Nat) (w : Word) :
    launch 0 (stack d (tape w))+ticks (stack d (tape w))=
      launch (3*count (stack d (tape w))) [parity w] := by
  rw [ticks,recover,Scan.doubleTime,symbol]
  have e : 2^(3*prior (stack d (tape w)))*launch (3*Scan.count prog (tape w)) [parity w]=
      launch (3*count (stack d (tape w))) [parity w] := by
    rw [count,recover,formula,formula,Nat.mul_add 3 (prior _),Nat.pow_add,Nat.mul_assoc]
  rw [e,Nat.add_sub_of_le (bound d w _)]

private theorem stopped {p : CTS.Program} (i : Nat) (v : Fin p.size) :
    (iterateSource CTS.next (⟨v,[]⟩ : CTS.Config p) i).tape=[] := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem moves {p : CTS.Program} {c : Fast.Clock} (g : c.Enabled p) {w : Word}
    {j u k : Nat} (a : c.E+u=launch j w)
    (e : (iterateSource CTS.next (Scan.state p j w) k).tape≠[]) :
    ∃ r, Scan.Path p c u k r ∧
      c.E+r=launch (j+3*k) (iterateSource CTS.next (Scan.state p j w) k).tape := by
  induction k generalizing w j u with
  | zero => exact ⟨u,.ready _,a⟩
  | succ k ih =>
    cases w with
    | nil => exact False.elim (e (stopped _ _))
    | cons b w =>
      rw [iterateSource,Scan.advance] at e
      have f : c.E+(u+cost p j b w)=launch (j+3) (w++production p j b) := by
        rw [←Nat.add_assoc,a,(Queue.crossed p j b w).2]
      obtain ⟨r,q,t⟩ := ih f e
      refine ⟨r,.step ((c.move g a _).mpr rfl) q,?_⟩
      rwa [iterateSource,Scan.advance,show j+3*(k+1)=j+3+3*k by omega]

theorem ended (d : Nat) (w : Word) :
    (iterateSource CTS.next (initial (stack d (tape w))) (count (stack d (tape w)))).tape=
      [parity w] := by
  rw [(history d w).1]
  cases parity w <;> rfl

theorem real (n d : Nat) (w : Word) :
    let v := stack d (tape w)
    Scan.Path prog (reader n v) 0 (count v) (ticks v) := by
  let v := stack d (tape w)
  have e : (iterateSource CTS.next (Scan.state prog 0 v) (count v)).tape=[parity w] := by
    rw [Scan.start]; exact ended d w
  obtain ⟨r,q,h⟩ := moves (table n v) (u:=0) (j:=0) (w:=v) (k:=count v) rfl
    (by rw [e];simp)
  rw [e,Nat.zero_add] at h
  change launch 0 v+r=launch (3*count v) [parity w] at h
  have p : r=ticks v := Nat.add_left_cancel (h.trans (timed d w).symm)
  rw [p] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
