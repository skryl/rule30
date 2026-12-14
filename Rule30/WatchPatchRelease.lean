import Rule30.WatchInfinite
import Rule30.WatchBankCase

/-!
The very same right template can drive the finite controller.
The first ten passes acquire the operands. Following paired
updates, a test either reports or transfers the stored mode into
later ordinary instructions.
-/
namespace Rule30.Watched.Control.Store.Banks.Patch

open Gates (Op result)

def program (n : Nat) (cs : List Nat) := hold 10 (waitFor n cs)

def residue (w n : Nat) := Banks.recover (word w 10 <<< 1) n

variable {w : Nat} {a b : Bool}

theorem release (h : Has w a b) (n : Nat) (cs : List Nat) :
    let s := input (program n cs) w
    if a ^^ b then First s (40+8*n+26)
    else Held (residue w n) (!a) ∧ Gap s (40+8*n+50) (input cs (residue w n)) := by
  obtain ⟨u,v⟩ := acquired h
  have t := loop (waitFor n cs) u
  dsimp only
  cases e : a ^^ b <;> rw [e] at v
  · obtain ⟨j,k⟩ := transfer v n cs
    have z := t.trans k
    rw [←Nat.add_assoc] at z
    exact ⟨j,z⟩
  have z := t.completes (exit_now v n cs)
  rw [←Nat.add_assoc] at z
  exact z

theorem run_ops (h : Has w a b) (n : Nat) (ops : List Instruction) :
    let s := input (program n (train ops probe)) w
    if a ^^ b then First s (40+8*n+26)
    else match verdict ops (!a) with
      | none => ¬ alarm.eventually s
      | some i => First s (40+8*n+50+(100*i+1)) := by
  have z := release h n (train ops probe)
  cases e : a ^^ b <;> rw [e] at z
  · simp only [Bool.false_eq_true,if_false] at z
    have p := exact_time ops z.1
    cases k : verdict ops (!a) <;> rw [k] at p
    · exact mt z.2.eventual.mp p
    rename_i i
    exact z.2.completes (n:=100*i+1) p
  exact z

theorem aligned (w n : Nat) (ops : List Instruction) (i : Nat)
    (hi : 155*(15+4*n+10*ops.length)≤i) :
    input (program (5*n) (train ops probe)) w (-↑i)=ground 0 i := by
  let c := program (5*n) (train ops probe)
  have d : (plan c).length=150+40*n+100*ops.length := by
    unfold c program
    rw [delay_cost,wait_cost,Store.duration,show (plan probe).length=60 by decide]
    omega
  have hw : span (plan c)=155*(15+4*n+10*ops.length) := by rw [span,d];omega
  have f := fixed (plan c) (by omega) (i-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  change input c w _=_
  rw [input,launch,left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [wall,List.length_ofFn]
  omega

def query (g : Op) (n : Nat) := hold (10+2*n) (test g probe)

theorem conditional (h : Has w a b) (g : Op) (n : Nat) :
    let s := input (query g n) w
    if result g (a ^^ b) (!a) then First s (40+8*n+time g)
    else ¬ alarm.eventually s := by
  obtain ⟨i,j⟩ := sustain h n
  have k := loop (test g probe) i
  have r := decide_at g j probe
  cases e : result g (a ^^ b) (!a) <;> rw [e] at r
  · simp only [Bool.false_eq_true,if_false] at r
    exact mt (k.trans r.2).eventual.mp (skip r.1.value)
  simp only [if_true] at r
  rw [show 4*(10+2*n)=40+8*n by omega] at k
  exact k.completes r

end Rule30.Watched.Control.Store.Banks.Patch
